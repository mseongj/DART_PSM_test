# 방향성 및 비콘 위상 리스크 기반 단말 단독 IEEE 802.11 적응형 절전 기법(DART-PSM)의 설계와 정형 검증

**Design and Formal Verification of a Client-Only Direction- and TBTT-Aware Risk-Adaptive Power Saving Mode (DART-PSM) for IEEE 802.11 Smartphones**

문성재\*  
\* 영남대학교 컴퓨터공학과 (학번: 22311972)

---

## 요약

상용 스마트폰의 IEEE 802.11 적응형 절전 모드(Adaptive Power Saving Mode, A-PSM)는 패킷 송수신 이후 고정된 Tail Time 동안 단말을 활성 상태(CAM)로 유지하여 Static PSM의 비콘(Beacon) 대기 지연을 완화하지만, 대화형 응답 대기 구간과 간헐적 백그라운드 트래픽을 구분하지 못해 유휴 청취(Idle Listening) 에너지를 과도하게 낭비한다. 본 논문은 운영체제(OS) 앱 정보나 액세스 포인트(AP) 수정 없이 단말 MAC 계층에서 단독 동작하는 방향성·TBTT 인지 위험 적응형 절전 기법(DART-PSM)을 제안한다. DART-PSM은 첫째, 비요청 단발성 다운링크(`More Data=0`)의 CAM 진입을 차단하고 직후 순수 TCP ACK를 `PM=1`로 필터링하되 DOZE 상태의 신규 소형 업링크(DNS/TCP SYN)는 즉시 CAM으로 진입시키는 입구 게이트를 적용한다. 둘째, 기대 비용 닫힌 수식을 바탕으로 후보 수면 시점의 다음 TBTT까지 잔여 시간을 2단계로 위상 정렬하고 2차 비콘 리스크 하한을 반영한 동적 Tail Time과 손익분기 수면 보류 가드를 결합한다. 셋째, 조기 수면 직후의 TIM 지시를 관찰하여 안전 가중치 $\beta$를 갱신하는 초경량 MIAD 피드백으로 지터 변화에 적응한다. 또한 무-FPU Wi-Fi NIC 펌웨어를 상정하여 핵심 결정 커널 8개 함수를 순수 스칼라 고정소수점 Rust 코드(최대 오차 32.45 $\mu\text{s}$)로 구현하고, Google Anneal과 Lean 4 독립 커널 리플레이를 통해 전체 크레이트(36/36 MIR 바디, 4,664개 커널 선언)의 무오버플로우·무 0나눗셈·안전 경계·단조성 불변식을 기계 검증하였다. 20-시드 동일 작업량 이산 사건 시뮬레이션 결과, DART-PSM은 Saha 2015 전력 모델 기준 상용 A-PSM(100 ms/200 ms) 대비 평균 전력을 각각 15.7%/27.6%, 유휴 청취 에너지를 39.8%/57.1%, Null Frame 전환 횟수를 50.6%/48.9% 절감하면서도 평균 페이지 로딩 시간(PLT) 증가를 2.2%(+7.3 ms) 이내로 억제하여 에너지-지연 곱($\text{EDP}_{\text{E2E}}$)을 각각 12.3%/24.4% 개선하였다. 동일 경향은 Halperin 2010 전력 모델 교차 검증($\text{EDP}_{\text{E2E}}$ 5.1%/12.7% 개선)에서도 일관되게 유지되었으며, 고지터 환경($\text{CV}=0.60$)에서 2단계 TBTT 위상 정렬과 MIAD 피드백이 꼬리 지연(p95/p99)과 EDP를 통계적으로 유의하게 억제함($p \le 0.0201$)을 확인하였다.

---

## I. Introduction

스마트폰에서 IEEE 802.11 무선랜(WLAN) 인터페이스는 디스플레이 및 메인 프로세서(SoC)와 함께 배터리 수명을 좌우하는 핵심 전력 소비원이다. 이를 완화하기 위해 IEEE 802.11 표준은 단말(STA)이 송수신할 데이터가 없을 때 라디오 회로를 저전력 수면(Doze) 상태로 전환하고 주기적인 비콘(Beacon) 시점에만 깨어나 버퍼링 여부를 확인하는 정적 절전 모드(Static Power Saving Mode, Static PSM)를 정의한다 [1]. 그러나 Static PSM은 기본 비콘 주기(Beacon Interval, BI $\approx 102.4\text{ ms}$) 단위로 다운링크 수신이 지연되어 대화형 웹 브라우징의 페이지 로딩 시간(Page Load Time, PLT)을 크게 악화시킨다. 이에 상용 스마트폰은 프레임 송수신 시 Null Frame의 Power Management(PM) 비트를 통해 즉시 상시 활성 모드(Constantly Awake Mode, CAM)로 전환하고, 마지막 패킷 이후 고정된 유예 시간(Tail Time, 통상 100–200 ms) 동안 유휴 상태가 지속될 때에만 다시 수면으로 복귀하는 적응형 절전 모드(Adaptive PSM, A-PSM)를 채택한다 [1], [2].

하지만 고정 Tail Time 기반의 상용 A-PSM은 포그라운드 대화형 웹 트래픽과 간헐적 백그라운드 푸시(Push)·Keep-alive 트래픽이 혼재된 실제 모바일 환경에서 두 가지 구조적 한계를 동시에 드러낸다. 첫째, 트래픽의 방향성과 국면(Phase)을 구분하지 못한다. 단말이 요청을 송신하여 서버 응답을 기다리는 구간, 다중 다운링크 버스트가 종료되는 시점, 그리고 단말의 요청 없이 도착한 단발성 백그라운드 패킷 모두에 동일한 CAM 진입과 고정 Tail Time을 적용하므로, 송수신 없이 채널만 감시하는 유휴 청취(Idle Listening, IL) 에너지 낭비와 불필요한 Null Frame 상태 전환 오버헤드가 누적된다 [2]. 둘째, IEEE 802.11 특유의 비대칭 비콘 지연 페널티를 고려하지 않는다. 유휴 청취를 줄이려고 Tail Time을 일률적으로 단축할 경우, 단말이 수면에 진입한 직후 후속 패킷이 도착하면 해당 패킷은 다음 목표 비콘 전송 시각(Target Beacon Transmission Time, TBTT)까지 최대 한 비콘 주기(약 100 ms) 동안 액세스 포인트(Access Point, AP)에 묶이는 심각한 꼬리 지연(Tail Latency) 페널티가 발생한다 [1]. 그럼에도 기존 A-PSM은 단말이 비콘 동기화를 통해 이미 정확히 인지하고 있는 다음 TBTT까지의 잔여 시간 정보를 Tail Time 결정에 전혀 활용하지 않는다.

기존 연구는 이러한 한계를 완화하기 위해 OS 계층의 애플리케이션 우선순위 라벨을 활용하는 기법(SAPSM) [2], AP 측에서 Tail Time 만료 전에 다운링크 프레임을 우선 스케줄링하는 기법(Wiotap) [3], 또는 물리계층(PHY) 클럭 주파수를 낮춰 유휴 청취 전력을 줄이는 기법(MILD) [4] 등을 제안하였다. 그러나 OS 라벨 기반 기법은 암호화된 QUIC/VPN 트래픽이나 백그라운드 서비스가 혼재된 환경에서 계층 간 결합과 분류 오버헤드를 수반하며, AP 또는 PHY 수정 기법은 이미 널리 보급된 상용 Wi-Fi 인프라 및 칩셋과의 즉각적인 호환성에 제약이 따른다. 또한 실제 스마트폰 Wi-Fi 네트워크 인터페이스 카드(NIC) 펌웨어는 부동소수점 연산장치(FPU)가 제한된 임베디드 정수 연산 환경에서 실시간으로 동작하므로, 수학적으로 제안된 적응형 타이머 수식이 고정소수점 구현 과정에서 정수 오버플로우나 0 나눗셈 같은 미정의 동작(Undefined Behavior, UB) 없이 안전 경계와 단조성을 보장하는지 엄밀히 검증될 필요가 있다.

본 논문은 이러한 배경에서 OS 앱 정보나 AP·PHY 수정 없이 단말 MAC 계층 단독으로 동작하는 **방향성 및 TBTT 인지 위험 적응형 절전 기법(Direction- and TBTT-Aware Risk-Adaptive Tail-Time PSM, DART-PSM)**을 제안하고, 핵심 의사결정 커널의 고정소수점 구현에 대해 Lean 4 [5] 기반 Rust 정형 검증 도구인 Google Anneal [6]로 전체 크레이트 수준의 기계 검증을 수행한다. 본 논문의 주요 기여는 다음 네 가지로 요약된다.

1. **입구·출구 통합 단말 단독 MAC 프로토콜 설계:** 단말이 로컬에서 직접 관찰 가능한 신호(패킷 방향성, MAC 페이로드 크기, 지수 가중 이동 평균 RTT/IAT 통계, 다음 TBTT 잔여 시간)만을 결합하여, 비요청 단발성 다운링크(`More Data=0`)의 CAM 진입을 입구에서 차단하고 직후 순수 TCP ACK를 `PM=1`로 필터링하면서도 DOZE 상태의 신규 소형 업링크(DNS 질의, TCP SYN)에 대한 즉각적 CAM 진입 활성성을 보장한다.
2. **2단계 TBTT 위상 정렬 기반 동적 Tail Time 및 MIAD 제어:** 기대 비용 닫힌 수식에서 발생하는 위상 지연과 2차 비콘 래핑(Wrap-around) 현상을 해결하기 위해 기하평균 가중치 기반의 2단계 TBTT 위상 정렬과 2차 비콘 리스크 하한($w_{\min}=0.25$)을 도출하고, 하드웨어 전환 손익분기 시간($T_{\text{be}}$) 가드 및 TIM 기반 초경량 MIAD(Multiplicative Increase Additive Decrease) 피드백을 통합한다.
3. **무-FPU 고정소수점 커널 구현 및 전체 크레이트 정형 검증:** 부동소수점 및 루프 없는 Q16 Padé `[2/2]` 자연로그 근사(실수 기준 최대 오차 32.45 $\mu\text{s}$)를 포함한 순수 스칼라 Rust `no_std` 커널(`dart_kernel`) 8개 공개 함수를 구현하고, Google Anneal 및 Lean 4 독립 커널 리플레이(`con-ron`)를 통해 전체 36/36 MIR 바디(4,664개 선언, 0 `sorry`)의 무-UB 및 수학적 불변식을 기계 증명하였다.
4. **동일 작업량 교차 검증 및 통계적 요인 분해(Ablation) 평가:** 20-시드 동일 작업량·시간 보존 검증 이산 사건 시뮬레이터(`dart_sim`)를 구축하여 두 종의 실측 기반 스마트폰 Wi-Fi 전력 프로파일, 3종 Ablation 모델, $\kappa$ 파레토 분석, 고지터($\text{CV} \in \{0.15, 0.35, 0.60\}$) 및 TCP Delayed ACK 스트레스 환경에서 DART-PSM의 에너지-지연 효율성과 구성 요소 간 시너지를 정량적으로 규명하였다.

---

## II. Background and Related Work

### 1. IEEE 802.11 Static PSM과 상용 Adaptive PSM의 동작 원리

IEEE 802.11 표준의 기본 절전 메커니즘인 Static PSM은 단말과 AP 간의 정밀한 시간 동기화와 비콘 기반 버퍼링 통지 절차로 구성된다 [1]. AP는 매 비콘 주기(기본 100 TU = 102.4 ms)마다 현재 64비트 타이밍 동기화 함수(Timing Synchronization Function, TSF) 타임스탬프를 포함한 비콘 프레임을 브로드캐스트한다. 단말은 Association 단계에서 결합된 AP의 BI와 TSF 기준 시각을 동기화하므로, 라디오 RF/베이스밴드 회로를 차단한 Doze 상태에서도 저전력 내부 클럭만으로 다음 TBTT 직전에 정확히 기상(Wake-up)하여 비콘을 수신할 수 있다(실제 채널에서는 CSMA/CA 매체 경쟁으로 인해 비콘 전송이 소폭 지연되는 지터가 존재한다) [1].

비콘 프레임 내부의 트래픽 지시 맵(Traffic Indication Map, TIM) 정보 요소에는 각 단말의 결합 식별자(Association ID, AID)에 대응하는 부분 가상 비트맵이 포함된다. 단말이 Doze 상태에서 수신한 비콘의 TIM 비트가 0이면 버퍼링된 유니캐스트 프레임이 없으므로 즉시 Doze로 복귀한다. 반면 TIM 비트가 1이면 단말은 AP에 `PS-Poll` 제어 프레임을 송신하여 버퍼링된 데이터 프레임 1개를 요청한다. AP가 전송하는 데이터 프레임의 Frame Control 필드 내 `More Data` 비트가 1인 경우 단말은 AP 버퍼에 잔여 프레임이 있음을 인지하고 `More Data=0`인 마지막 프레임을 수신할 때까지 연속으로 `PS-Poll`을 전송한 뒤 Doze로 복귀한다 [1]. 이 구조는 유휴 전력을 극소화하지만, 임의 시점에 AP에 도착한 다운링크 패킷이 평균 약 $\text{BI}/2$($\approx 51.2\text{ ms}$), 최악의 경우 $\text{BI}$ 전체에 가까운 버퍼링 지연을 겪으며 매 프레임마다 `PS-Poll` 핸드셰이크 오버헤드가 추가된다.

이러한 지연 문제를 해소하기 위해 실제 스마트폰 Wi-Fi 드라이버와 펌웨어는 표준 프레임 헤더의 PM 비트를 응용한 상용 A-PSM을 사용한다 [1], [2]. 단말은 업링크 데이터를 송신하거나 비콘에서 `TIM=1`을 감지하는 즉시 `PM=0`으로 설정된 데이터 프레임 또는 Null Data 프레임(24바이트 MAC 헤더)을 AP로 전송하여 CAM(Awake) 상태로 전환한다. CAM 상태의 단말에 대해 AP는 버퍼링된 프레임과 후속 다운링크 패킷을 `PS-Poll` 없이 즉시 연속 전송하므로 웹 요청-응답 지연이 크게 줄어든다. 이후 단말은 마지막 프레임 송수신 시점으로부터 고정된 Tail Time 타이머(통상 100 ms 또는 200 ms)를 가동하며, 해당 시간 동안 추가 트래픽이 없으면 `PM=1`인 Null Data 프레임(24바이트 MAC 헤더)을 송신하고 AP의 MAC ACK를 확인한 뒤 Doze 상태로 복귀한다.

상용 A-PSM의 핵심 병목은 이 고정 Tail Time 구간 전체가 송수신 없는 고전력 유휴 청취 상태라는 점이다. 스마트폰 통합 Wi-Fi 칩셋에서 유휴 청취 전력은 수신 전력의 75–85%에 달하는 반면 Doze 전력은 그 수십 분의 1 수준에 불과하므로, 짧은 웹 객체 버스트 종료 후 또는 수 초마다 반복되는 100바이트 내외의 메신저 푸시·Keep-alive 패킷 직후에도 매번 100–200 ms씩 깨어 있는 구조는 막대한 에너지 손실을 유발한다 [2]. 반대로 Tail Time을 단순히 10–30 ms로 일괄 축소하면 웹 서버 응답이 조금만 지연되어도 단말이 먼저 잠드는 조기 수면(False Sleep)이 빈발하여, 다음 TBTT까지 최대 100 ms 이상 대기하는 비대칭 지연 페널티로 인해 꼬리 지연과 PLT가 급격히 악화된다.

### 2. 선행 연구 분석 및 연구 공백

IEEE 802.11 절전 모드의 에너지-지연 트레이드오프를 개선하기 위한 선행 연구는 크게 단말 주도 적응 기법, AP 협조 스케줄링, 물리계층 하드웨어 최적화, 기계학습 기반 제어, 그리고 차세대 표준 확장으로 분류할 수 있다.

초기 단말 주도 연구인 Bounded Slowdown(BSD) 프로토콜 [7]은 웹 브라우징의 지연 증가율을 목표 상한 이하로 제한하기 위해 단말이 유휴 상태를 유지한 시간에 비례하여 청취 주기(Listen Interval)를 점진적으로 늘리는 방식을 제안하였다. 그러나 BSD는 비콘 주기 단위의 장기 유휴 구간을 대상으로 하며, 단일 비콘 주기 내부에서 발생하는 상용 A-PSM의 Tail Time 유휴 청취와 단발성 백그라운드 푸시로 인한 불필요한 CAM 진입을 직접 억제하지는 못한다. 스마트폰 환경을 겨냥한 SAPSM [2]은 OS 계층에서 패킷을 생성한 애플리케이션의 우선순위를 판별하여, 웹 브라우저 등 지연 민감 포그라운드 앱에만 A-PSM(CAM 전환)을 허용하고 이메일 동기화·백그라운드 푸시 등 저우선순위 앱은 Static PSM을 유지함으로써 최대 56%의 에너지를 절감하였다. 그러나 SAPSM은 OS 커널·앱 라벨 정보에 강하게 의존하며, 단일 앱 내부에서 혼합 발생하는 백그라운드 트래픽이나 암호화된 터널·QUIC 트래픽에 범용적으로 적용하기 어렵고, CAM 진입 이후의 Tail Time 자체는 여전히 고정값에 의존한다.

AP 측 협조 기법으로 NAPman [8]은 다중 절전 단말이 공존할 때 발생하는 채널 경쟁과 불필요한 기상을 방지하기 위해 AP 내부에 에너지 인지 공정 스케줄러와 가상화 격리 기법을 도입하였다. 또한 Wiotap [3]은 AP가 연결된 IoT·모바일 단말의 Tail Time 만료 시점을 추적하여 만료 직전에 다운링크 프레임을 우선 전달함으로써 조기 수면과 추가 비콘 대기를 줄였다. 그러나 NAPman과 Wiotap 모두 기존에 광범위하게 배포된 상용 AP의 펌웨어 또는 스케줄러 수정을 전제로 하므로 단말 단독 배포가 불가능하다. 물리계층 접근인 MILD [4]는 유휴 청취 구간 동안 Wi-Fi 수신기의 샘플링 클럭을 다운클럭(Down-clocking)하여 최대 23.6%의 유휴 청취 에너지를 절감하였다. MILD는 MAC 계층의 Tail Time 제어와 직교하는 유망한 최적화이지만, 물리계층 클럭 스케일링과 동기화 회로 변경이 필요하여 기존 상용 스마트폰 NIC에 소프트웨어만으로 적용할 수 없다.

최근에는 트래픽 패턴 변화에 적응하기 위해 강화학습(Q-learning)으로 단말의 Listen Interval을 동적 조절하는 연구 [9]와, 머신러닝으로 트래픽 분류 및 절전 파라미터를 최적화하는 광범위한 연구 동향 [10]이 보고되었다. 그러나 ML/RL 기반 기법은 학습 수렴 구간 동안의 성능 변동성과 모델 추론·메모리 오버헤드가 존재하며, 결정 경계가 블랙박스 형태여서 제약된 무-FPU NIC 펌웨어에 이식하거나 안전 경계·단조성을 수학적으로 보증하기 어렵다. 한편 차세대 표준 측면에서 Wi-Fi 6(IEEE 802.11ax)는 AP와 단말이 협상을 통해 예정된 기상 시각을 예약하는 Target Wake Time(TWT) [11]을 도입하였고, Wi-Fi 8(IEEE 802.11bn)에서는 인프라 측 에너지 절감을 위해 Scheduled AP Power Save 및 Dynamic AP Power Save(DPS)로 대표되는 AP 절전 모드 프레임워크 [12]가 논의되고 있다. 그러나 이러한 표준 확장은 AP와 단말 양측의 신세대 하드웨어 지원을 요구하며, 예측이 어려운 비주기적 대화형 웹 트래픽과 기존 레거시 AP 환경에서는 여전히 단말 측 상용 A-PSM의 Tail Time 최적화가 핵심 과제로 남는다.

표 1은 주요 선행 기법들과 본 논문에서 제안하는 DART-PSM의 구현 계층, 수정 범위 및 핵심 배포 제약을 비교하여 정리한 것이다. 요약하면 기존 연구들은 (1) OS 앱 라벨이나 AP·PHY 수정 없이 순수 단말 MAC 계층에서만 동작하면서, (2) 비요청 단발성 다운링크의 CAM 진입 차단과 2단계 TBTT 위상 정렬 기반 동적 Tail Time·초경량 피드백을 결합하고, (3) 무-FPU 고정소수점 구현의 무-UB 및 수학적 불변식을 정형 검증한 통합 해법을 제시하지 못하였다. 본 논문의 DART-PSM은 바로 이 연구 공백을 겨냥한다.

**표 1. 기존 IEEE 802.11 절전 기법의 구현 계층, 수정 범위 및 배포 제약 비교**  
**Table 1. Comparison of existing IEEE 802.11 power-saving schemes by implementation layer, modification scope, and deployment constraints.**

| 기법 | 구현 계층 / 수정 범위 | 핵심 절전 메커니즘 | 주요 한계 및 배포 제약 |
| :--- | :--- | :--- | :--- |
| Static PSM [1] | MAC (표준 기본) | TBTT 주기 기상, TIM 확인, `PS-Poll` 기반 패킷 수신 | 평균 $\approx \text{BI}/2$ 버퍼링 지연으로 대화형 웹 PLT 급증 |
| 상용 A-PSM [1], [2] | 단말 MAC (표준 호환) | Null Frame(`PM=0/1`)으로 CAM 전환 후 고정 Tail Time 유지 | 응답 대기와 단발성 푸시 미구분, 심각한 유휴 청취 에너지 낭비 |
| BSD [7] | 단말 MAC | 유휴 지속 시간에 비례한 동적 Listen Interval 조절 | 비콘 주기 단위 제어로 비콘 내 고정 Tail Time 낭비 미해결 |
| SAPSM [2] | 단말 OS + MAC | 앱 우선순위 분류 기반 저우선순위 앱 CAM 전환 억제 | OS/앱 라벨 의존성, 고정 Tail Time 유지, TBTT 위상 미고려 |
| NAPman [8], Wiotap [3] | AP MAC 스케줄러 | AP 가상화 격리 스케줄링 [8], Tail 만료 전 DL 우선 전송 [3] | 기존 보급형 AP 펌웨어 수정 필수 (단말 단독 배포 불가) |
| MILD [4] | 단말 PHY 하드웨어 | 유휴 청취 구간 수신기 다운클럭(Down-clocking) 적용 | PHY 클럭 스케일링 하드웨어 변경 필요 (MAC 타이머 최적화와 직교) |
| RL / ML 기반 PSM [9], [10] | 단말 MAC / 상위 제어 | Q-learning 기반 Listen Interval 조절 및 트래픽 분류 | 수렴 지연·추론 비용 존재, 무-FPU 펌웨어 정형 안전성 보증 부재 |
| Wi-Fi 6 TWT / Wi-Fi 8 AP PS [11], [12] | AP + 단말 표준 확장 | 예약형 기상 스케줄(TWT) [11] 및 AP 절전 모드(Scheduled/Dynamic AP Power Save) [12] | 차세대 AP·STA 동시 지원 필요, 비주기적 웹 트래픽 대응 제한 |
| **DART-PSM (제안 기법)** | **단말 MAC 단독 (무-FPU)** | **입구 게이트 + 2단계 TBTT 위상 정렬 동적 Tail Time + MIAD + Anneal 정형 검증** | **OS·AP·PHY 무수정, 기계 검증 무-UB 커널 (단, 소형 UL 예외 및 단일 BSS 전제)** |

---

## III. DART-PSM

### 1. 제안 기법의 개요

DART-PSM(v1.2)은 OS 애플리케이션 정보나 AP·PHY 수정 없이 단말 Wi-Fi MAC 계층에서 단독으로 동작하며, 상용 A-PSM의 두 가지 구조적 한계(트래픽 방향·국면 미구분으로 인한 유휴 청취 낭비와 비대칭 TBTT 지연 페널티 무시)를 동시에 해소하기 위해 세 가지 경량 메커니즘을 유기적으로 결합한다. 첫째, **입구 게이트(Option B Entry Gate)**는 단말이 먼저 요청하지 않은 단발성 다운링크(백그라운드 푸시·Keep-alive)가 CAM으로 불필요하게 진입하는 것을 차단하고 직후 순수 TCP ACK를 `PM=1`로 처리하되, 수면 상태에서 발생하는 신규 소형 업링크(DNS 질의, TCP SYN)는 즉시 CAM으로 진입시켜 대화형 세션의 응답성을 보전한다. 둘째, **2단계 TBTT 위상 정렬 기반 동적 Tail Time 및 손익분기 가드**는 현재 국면의 지연 통계와 후보 수면 시점의 다음 TBTT까지 잔여 시간을 기대 비용 볼록 최적화 수식에 결합하여 위험 대비 유휴 청취 비용을 최소화하며, 타이머 만료 시점이 다음 비콘에 근접한 경우 불필요한 수면 전환을 보류한다. 셋째, **온라인 MIAD 피드백 제어**는 조기 수면 직후 첫 비콘의 TIM 지시만을 관찰하여 안전 가중치 $\beta$를 자율 조절함으로써 네트워크 지터 변동에 강인하게 적응한다.

제안 기법의 단말 MAC 제어는 네 개의 상태로 구성된 유한 상태 머신(Finite State Machine, FSM)으로 동작한다.
- **`DOZE`:** 라디오 저전력 수면 상태이다. 매 TBTT 직전에 기상하여 비콘을 수신하며, `TIM=0`이면 즉시 `DOZE`를 유지하고 `TIM=1`이면 `BEACON_POLL`로 전이한다.
- **`BEACON_POLL`:** 단말이 CAM에 진입하기 전 AP 버퍼에 적재된 프레임의 버스트 여부를 탐침하는 입구 판별 상태이다. `PS-Poll` 1회를 송신하여 수신한 첫 다운링크 프레임의 `More Data` 비트가 0이면 단발성 패킷으로 판별하고 `DOZE`로 즉시 복귀하며, `More Data=1`이면 다중 패킷 버스트로 간주하고 `Null(PM=0)`을 송신하여 `CAM_DL_BURST`로 진입한다.
- **`CAM_UL_WAIT`:** 단말이 유효 업링크 요청을 송신한 직후 서버의 첫 응답을 대기하는 활성 상태이다. 응답 RTT 통계($\mu_{\text{UL}}, \sigma_{\text{UL}}$)와 높은 후속 도착 확률($p_{\text{UL}}$)을 적용한 동적 Tail Timer를 가동한다.
- **`CAM_DL_BURST`:** 다운링크 응답이 도착하여 다중 세그먼트 버스트를 연속 수신 중인 활성 상태이다. 버스트 내 패킷 간격(IAT) 통계($\mu_{\text{DL}}, \sigma_{\text{DL}}$)와 상대적으로 짧은 버스트 종료 확률($p_{\text{DL}}$)을 적용하여 버스트 종료 직후 신속히 수면으로 복귀한다.

그림 1은 상용 A-PSM과 제안 기법 DART-PSM의 동작 차이를 단발성 백그라운드 푸시(Episode 1)와 대화형 웹 요청-응답 버스트(Episode 2) 두 에피소드로 대비하여 보여준다. 상용 A-PSM은 단발성 푸시에도 즉시 `Null(PM=0)`로 CAM에 진입해 고정 Tail Time 동안 유휴 청취를 낭비하고, 웹 버스트 종료 후에도 다음 TBTT 위상과 무관하게 긴 고정 타이머를 유지한다. 반면 DART-PSM은 Episode 1에서 `BEACON_POLL`을 통해 `More Data=0`을 확인하고 CAM 진입 자체를 생략하며 직후 52바이트 Pure TCP ACK도 `PM=1`로 전송해 유휴 청취를 제거한다. Episode 2에서는 신규 웹 요청 시 즉시 `CAM_UL_WAIT`로 진입하고, 응답 수신 후 `CAM_DL_BURST`로 전환해 TBTT 잔여 시간과 $T_{\text{be}}$ 가드에 정렬된 짧은 동적 Tail Time으로 수면하며 다음 비콘의 TIM 결과에 따라 $\beta$를 갱신한다.

![상용 A-PSM과 제안 기법 DART-PSM의 동작 타임라인 비교](../figures/fig5_protocol_timeline.pdf)

**그림 1. 상용 A-PSM과 제안 기법 DART-PSM의 동작 타임라인 비교**  
**Fig. 1. Operational timeline comparison between commercial A-PSM and proposed DART-PSM.**

### 2. 제안 기법의 동작 원리 및 상세 설계

#### 가. Option B 입구 게이트 및 수정된 업링크 이벤트 처리

상용 모바일 트래픽은 QUIC(HTTP/3)과 VPN 암호화 비중이 높아 전송 계층 TCP 헤더를 직접 파싱하는 계층 간(Cross-layer) 방식은 범용성이 떨어진다. 따라서 DART-PSM은 프로토콜·암호화 여부와 무관하게 MAC 계층 페이로드 길이 임계치 $L_{\text{th}}$만으로 순수 TCP ACK를 식별한다. 여기서 IPv4+TCP 타임스탬프 옵션 포함 Pure ACK(52바이트)는 차단하되, 세션 개시 패킷인 TCP SYN(60바이트)과 DNS 질의(약 70바이트)가 오분류되지 않도록 $L_{\text{th}} = 56\text{ B}$로 설정한다.

더 나아가 `DOZE` 상태에서 단말이 자발적으로 송신하는 신규 소형 업링크(예: 56바이트 이하의 소형 제어 요청)가 영구적으로 CAM 진입을 거부당하는 활성성(Liveness) 결함을 방지하기 위해, 순수 TCP ACK 필터링은 직전 다운링크 수신 시각 $t_{\text{last\_dl}}$ 이후 매우 짧은 응답 창 $W_{\text{ack}} = 5\text{ ms}$ 이내에 발생한 소형 업링크에만 한정한다(Linux/Android TCP의 유휴 후 QuickACK 1–2 ms 동작 반영). 이에 따라 임의 시점 $t_{\text{now}}$에 길이 $L$인 업링크 프레임이 도착할 때의 MAC 액션 결정 규칙(`next_phase_on_ul`)은 다음과 같이 정의된다.

$$
\text{is\_post\_dl\_ack} \;\triangleq\; (L \le L_{\text{th}}) \;\land\; \text{has\_last\_dl} \;\land\; (t_{\text{now}} \ge t_{\text{last\_dl}}) \;\land\; (t_{\text{now}} - t_{\text{last\_dl}} \le W_{\text{ack}})
\tag{1}
$$

- 현재 상태가 `DOZE` 또는 `BEACON_POLL`일 때: $\text{is\_post\_dl\_ack}$가 참이면 `PM=1`로 송신 후 즉시 `DOZE`를 유지(`StayDozePm1`)하고, 거짓이면 크기가 작더라도 신규 활성 요청으로 간주하여 `PM=0`으로 즉시 `CAM_UL_WAIT`에 진입(`EnterCamUlWait`)한다.
- 현재 상태가 `CAM_UL_WAIT` 또는 `CAM_DL_BURST`일 때: $L > L_{\text{th}}$이면 `CAM_UL_WAIT`로 전환·타이머를 갱신(`EnterCamUlWait`)하고, $L \le L_{\text{th}}$이면 다운링크 수신에 대한 수동적 ACK로 간주하여 진행 중인 Tail Timer를 리셋하지 않는다(`KeepCamState`).

#### 나. 국면별 EWMA 통계 추정 및 기대 비용 기반 동적 Tail Time

단말은 응답 대기 국면($s = \text{UL}$)과 버스트 수신 국면($s = \text{DL}$)의 평균 지연 $\mu_s$와 편차 $\sigma_s$를 TCP 표준 재전송 타이머(RFC 6298) [13]의 계수 $\alpha = 1/8$, $\gamma = 1/4$을 차용한 정수 지수 가중 이동 평균(EWMA)으로 추적한다. 이상치 오염을 막기 위해 UL 응답 RTT 표본은 500 ms 이하, DL 버스트 내 IAT 표본은 100 ms 이하일 때만 갱신하며, 편차 $\sigma_s$는 $[\sigma_{\min}, \sigma_{\max}] = [2, 40]\text{ ms}$ 범위로 제한한다.

$$
\sigma_s \leftarrow \text{clamp}\!\left(\frac{3\sigma_s + |x - \mu_s| + 2}{4},\; \sigma_{\min},\; \sigma_{\max}\right), \qquad \mu_s \leftarrow \frac{7\mu_s + x + 4}{8}
\tag{2}
$$

후속 패킷 도착 시각의 기준점을 단순 중앙값 $\mu_s$로 두면 약 50% 확률로 조기 수면이 발생하고, 수면 시점이 다음 TBTT를 살짝 넘길 때 발생하는 2차 비콘 래핑(Wrap-around)이 꼬리 지연을 증폭시킨다. 이를 해결하기 위해 DART-PSM v1.2는 기준선을 $b_s = \mu_s + \sigma_s$로 상향 보정하고, 기준선 이후 추가 대기 마진 $m \ge 0$을 둘 때 후속 패킷이 마진 이후에 도착할 꼬리 확률을 지수 상계 $S_s(m) = \exp(-m/\sigma_s)$로 모형화한다. 이때 유휴 청취 에너지 비용과 조기 수면에 따른 비콘 대기 지연 리스크의 가중 합으로 기대 비용 함수 $J_s(m)$을 정의한다.

$$
J_s(m) = \left(P_{\text{idle}} - P_{\text{sleep}}\right) m \;+\; \lambda \cdot \beta \cdot p_s \cdot \left(w_{\text{tbtt}} \cdot \text{BI}\right) \cdot e^{-m/\sigma_s}
\tag{3}
$$

여기서 $P_{\text{idle}} - P_{\text{sleep}}$은 수면 대신 깨어 있을 때 발생하는 한계 유휴 청취 전력, $\lambda$는 에너지 대비 지연 페널티 가중치, $\beta$는 MIAD 온라인 안전 계수, $p_s \in \{p_{\text{UL}}, p_{\text{DL}}\}$는 국면별 후속 패킷 존재 확률, $w_{\text{tbtt}} \in [w_{\min}, 1]$는 다음 TBTT 잔여 시간에 따른 정규화 리스크 가중치이다. 정규화 단일 설계 노브 $\kappa \triangleq \lambda \cdot \text{BI} / (P_{\text{idle}} - P_{\text{sleep}})$(단위: ms)을 도입하면 $J_s''(m) > 0$인 볼록 함수의 1계 최적 조건($J_s'(m)=0$)으로부터 다음의 닫힌 최적 마진 $m_s^*(w)$와 안전 경계 클램핑 Tail Time $T_{\text{tail}}(w)$가 도출된다.

$$
m_s^*(w) = \sigma_s \cdot \max\!\left(0,\; \ln\!\left(\frac{\beta \cdot \kappa \cdot p_s \cdot w}{\sigma_s}\right)\right)
\tag{4}
$$

$$
T_{\text{tail}}(w) = \text{clamp}\!\left(\mu_s + \sigma_s + m_s^*(w),\; T_{\min},\; T_{\max}\right)
\tag{5}
$$

#### 다. 2단계 TBTT 위상 정렬 및 2차 비콘 리스크 하한

식 (4)의 $w_{\text{tbtt}}$를 단순 기준점 $t_{\text{now}} + \mu_s$에서 계산하면 실제 타이머 만료 시각 $t_{\text{now}} + T_{\text{tail}}$과 위상차(Phase Lag)가 생겨, 정작 잠드는 순간에는 다음 TBTT 직후로 래핑되는 역설이 발생할 수 있다. 또한 $w_{\text{tbtt}}$를 $T_{\text{rem}}^{\text{proj}}/\text{BI}$에 비례시켜 0까지 낮추면, TBTT 직전 수면 시 후속 패킷이 해당 비콘 이후에 도착하여 2차 비콘까지 대기하는 잔여 리스크를 과소평가하게 된다. DART-PSM v1.2는 이를 다음의 **2단계 TBTT 위상 정렬**로 해결한다.

1. **1단계(명목 수면 시점 추정):** 균등 위상 분포 $W \sim \text{Uniform}(w_{\min}, 1)$에서 $\ln(W)$의 젠센(Jensen) 부등식 편향을 제거한 정확한 기하평균 가중치 $w_{\text{geom}} = \exp(\mathbb{E}[\ln W]) \approx 0.58397$($w_{\min}=0.25$ 기준, Q16 정수 `38271`)을 식 (5)에 대입하여 명목 후보 수면 기간 $t_{\text{nom}} = T_{\text{tail}}(w_{\text{geom}})$을 산출한다.
2. **2단계(투영 잔여 시간 및 최종 가중치 계산):** 실제 후보 수면 시각 $(t_{\text{now}} + t_{\text{nom}})$에서 다음 TBTT까지의 투영 잔여 시간 $T_{\text{rem}}^{\text{proj}} \in (0, \text{BI}]$을 64비트 오버플로우 없는 모듈러 차분(식 (6))으로 계산한 뒤, 2차 비콘 잔여 리스크 하한 $w_{\min} = 0.25$를 반영한 위상 가중치(식 (7))로 최종 Tail Time $T_{\text{tail}}^{\text{final}} = T_{\text{tail}}(w_{\text{tbtt}})$을 확정한다.

$$
T_{\text{rem}}^{\text{proj}}(t_{\text{now}}, t_{\text{nom}}, \text{BI}) =
\begin{cases}
r - \delta, & r > \delta \\
\text{BI} - (\delta - r), & r \le \delta
\end{cases}
\quad \text{where } r = \text{BI} - (t_{\text{now}} \bmod \text{BI}),\; \delta = t_{\text{nom}} \bmod \text{BI}
\tag{6}
$$

$$
w_{\text{tbtt}} = w_{\min} + (1 - w_{\min}) \cdot \frac{T_{\text{rem}}^{\text{proj}}}{\text{BI}} = 0.25 + 0.75 \cdot \frac{T_{\text{rem}}^{\text{proj}}}{\text{BI}} \in [0.25,\; 1.00]
\tag{7}
$$

#### 라. 하드웨어 손익분기 가드 및 온라인 MIAD 피드백

동적 Tail Timer가 만료되는 시각 $t_{\text{exp}}$에 다음 TBTT까지 남은 시간 $T_{\text{rem}}(t_{\text{exp}}) = \text{BI} - (t_{\text{exp}} \bmod \text{BI})$가 너무 짧으면, `Null(PM=1)` 송신 및 RF 수면·기상 전환 에너지가 짧은 수면으로 얻는 절감분을 초과한다. 이에 DART-PSM은 전환 오버헤드 에너지 $E_{\text{ov}}$와 소요 시간 $t_{\text{ov}}$, 그리고 평균 비콘 경쟁 지터 $\bar{j}_{\text{bcn}} = 1.0\text{ ms}$로부터 도출되는 하드웨어 손익분기 시간 $T_{\text{be}}$(식 (8))를 가드로 적용하여 $T_{\text{rem}}(t_{\text{exp}}) \le T_{\text{be}}$이면 수면 전환을 보류하고 비콘 수신까지 깨어 있는다.

$$
T_{\text{be}} = \left\lceil \frac{E_{\text{ov}} - P_{\text{sleep}}\, t_{\text{ov}}}{P_{\text{idle}} - P_{\text{sleep}}} + \bar{j}_{\text{bcn}} \right\rceil
\tag{8}
$$

한편 지터가 급증하거나 트래픽 분포가 변할 때 고정 $\kappa$만으로 과도한 조기 수면을 막기 위해, DART-PSM은 동적 Tail Timer 만료로 수면에 진입한 경우(`early_sleep_flag = true`) 직후 첫 비콘의 TIM 비트를 관찰하여 안전 가중치 $\beta \in [\beta_{\min}, \beta_{\max}] = [0.25, 4.0]$를 식 (9)의 MIAD 규칙으로 갱신한다.

$$
\beta \leftarrow
\begin{cases}
\min\!\left(\beta \cdot \gamma_{\text{up}},\; \beta_{\max}\right), & \text{if } \text{TIM} = 1 \text{ (조기 수면 오판)} \\
\max\!\left(\beta - \delta_{\text{down}},\; \beta_{\min}\right), & \text{if } \text{TIM} = 0 \text{ (정상 수면)}
\end{cases}
\tag{9}
$$

여기서 v1.2 계수 $\gamma_{\text{up}} = 6/5 = 1.20$, $\delta_{\text{down}} = 20/1024 \approx 0.0195$는 $\beta = 1.0$ 근방에서 평형 조기 수면율 $q_{\text{eq}} = \delta_{\text{down}} / (\delta_{\text{down}} + (\gamma_{\text{up}} - 1)\beta) \approx 8.9\%$를 형성한다. 따라서 정상 지터 환경에서는 $\beta$가 상한(4.0)에 포화되지 않고 1.0–2.0 구간에서 안정적으로 수렴하며, 고지터 환경에서는 조기 수면 증가에 즉각 반응하여 $\beta$를 상향 확장함으로써 꼬리 지연을 억제한다.

표 2는 튜닝 의존성에 대한 비판을 방지하기 위해 DART-PSM v1.2의 모든 매개변수를 4개 범주로 분류하여 정리한 것이며, 실질적인 성능-에너지 설계 노브는 단일 스칼라 $\kappa$로 집약된다. 이어지는 Algorithm 1은 위 네 가지 이벤트 처리 절차를 통합한 DART-PSM v1.2의 전체 의사코드이다.

**표 2. DART-PSM v1.2 파라미터 4분류 및 기본값**  
**Table 2. Four-category parameter taxonomy and default values of DART-PSM v1.2.**

| 분류 | 기호 / 파라미터 | 기본값 | 설정 근거 및 역할 |
| :--- | :--- | :--- | :--- |
| **1. 표준·하드웨어 고정** | $\text{BI}$ | `102.4 ms` (100 TU) | IEEE 802.11 기본 비콘 주기 [1] |
| | $T_{\text{be}}$ | `3.77 ms` / `3.34 ms` (IV장 두 프로파일 기준) | 식 (8) 기반 RF 전환·Null Frame 손익분기 시간 (자동 산출) |
| **2. 표준 차용 계수** | $\alpha,\; \gamma$ | `1/8`, `1/4` | RFC 6298 TCP RTT/RTTVAR EWMA 표준 계수 [13] |
| **3. 내부 안전·모델 상수** | $L_{\text{th}},\; W_{\text{ack}}$ | `56 B`, `5 ms` | 52 B IPv4+TS Pure ACK와 60 B SYN 분리 및 QuickACK 창 |
| | $p_{\text{UL}},\; p_{\text{DL}}$ | `0.85` (870/1024), `0.55` (563/1024) | UL 응답 대기 및 DL 버스트 지속 사전 확률 |
| | $w_{\min},\; w_{\text{geom}}$ | `0.25`, `0.58397` (`38271/65536`) | 2차 비콘 리스크 하한 및 Uniform$(0.25,1)$ 기하평균 |
| | $[\sigma_{\min}, \sigma_{\max}]$ | `[2 ms, 40 ms]` | EWMA 편차 0 나눗셈 및 극단 발산 방지 경계 |
| | $[T_{\min}, T_{\max}]$ | `[5 ms, 150 ms]` | 동적 Tail Time 하드웨어 안전 경계 |
| | $\gamma_{\text{up}},\; \delta_{\text{down}},\; [\beta_{\min}, \beta_{\max}]$ | `6/5` (`1.20`), `20/1024`, `[0.25, 4.0]` | 비포화 평형($q_{\text{eq}} \approx 8.9\%$)을 위한 MIAD 갱신 계수 |
| **4. 단일 조절 노브** | **$\kappa$** | **`150 ms`** | **에너지-지연 트레이드오프 조절용 단일 스칼라 노브** |

```text
Algorithm 1: DART-PSM v1.2 Client-Only MAC Decision Procedure
─────────────────────────────────────────────────────────────────────────
State: st ∈ {DOZE, BEACON_POLL, CAM_UL_WAIT, CAM_DL_BURST}
       (μ_UL, σ_UL) ← (40ms, 15ms); (μ_DL, σ_DL) ← (10ms, 5ms)
       β ← 1.0 (Q10: 1024); early_sleep ← false; defer_bcn ← false

Event 1: OnBeaconRx(t_now, tim_bit)
  if early_sleep then
    β ← update_beta_miad(β, tim_bit, β_min, β_max)   // Eq. (9)
    early_sleep ← false
  if defer_bcn then
    defer_bcn ← false
    if tim_bit == 0 then
      TxNull(PM=1); st ← DOZE; return
    else
      st ← CAM_DL_BURST; ArmTailTimer(DL, t_now); return
  if st == DOZE then
    if tim_bit == 1 then
      st ← BEACON_POLL; TxPsPoll()                    // Option B Entry Gate
    else
      StayDoze()

Event 2: OnUplinkArrival(t_now, pkt)                  // Revised Event 2
  act ← next_phase_on_ul(st, pkt.len, t_now, has_last_dl, t_last_dl, L_th, W_ack)
  if act == StayDozePm1 then
    TxData(pkt, PM=1); st ← DOZE                      // Post-DL Pure ACK
  else if act == EnterCamUlWait then
    defer_bcn ← false                                 // Cancel pending sleep deferral
    TxData(pkt, PM=0); st ← CAM_UL_WAIT; t_ul_sent ← t_now
    ArmTailTimer(UL, t_now)
  else                                                // KeepCamState
    defer_bcn ← false
    TxData(pkt, PM=0)                                 // Do not reset timer

Event 3: OnDownlinkRx(t_now, pkt, more_data)
  if st == BEACON_POLL then
    has_last_dl ← true; t_last_dl ← t_now
    if more_data == 0 then
      st ← DOZE                                       // Single BG push: bypass CAM
    else
      defer_bcn ← false
      TxNull(PM=0); st ← CAM_DL_BURST; ArmTailTimer(DL, t_now)
  else                                                // Already in CAM
    defer_bcn ← false                                 // Cancel pending sleep deferral
    if st == CAM_UL_WAIT and t_ul_sent != None then
      UpdateEwma(μ_UL, σ_UL, t_now - t_ul_sent)       // Eq. (2), <= 500ms
      t_ul_sent ← None
    else if has_last_dl then
      UpdateEwma(μ_DL, σ_DL, t_now - t_last_dl)       // Eq. (2), <= 100ms
    has_last_dl ← true; t_last_dl ← t_now
    st ← CAM_DL_BURST; ArmTailTimer(DL, t_now)

Event 4: OnTailTimerExpire(t_exp)
  if should_defer_sleep_to_beacon(t_exp, BI, T_be) then
    defer_bcn ← true                                  // Wait for imminent Beacon
  else
    TxNull(PM=1); st ← DOZE; early_sleep ← true

Subroutine ArmTailTimer(phase, t_now):
  T_tail ← compute_tail_time_us(phase, OneSigma, t_now, μ_s, σ_s, β, κ, BI, T_min, T_max)
  CancelExistingTimer(); Schedule(TailTimerExpire, t_now + T_tail)
```

### 3. 무-FPU 고정소수점 구현 및 정형 검증

실제 스마트폰 Wi-Fi NIC 펌웨어는 부동소수점 연산장치(FPU)와 동적 메모리 할당을 사용할 수 없는 제약된 임베디드 환경에서 마이크로초 단위로 인터럽트를 처리한다. 이에 본 논문은 DART-PSM의 핵심 의사결정 로직을 외부 의존성이 전혀 없는 `#![no_std]` Rust 크레이트(`crates/dart_kernel`)로 분리하고, 모든 시간은 마이크로초 단위 부호 없는 64비트 정수(`u64`), 확률·가중치·로그 값은 고정소수점(Q10: $2^{10}=1024$, Q16: $2^{16}=65536$) 순수 스칼라 연산만으로 구현하였다.

특히 식 (4)의 자연로그 항은 FPU나 룩업 테이블, 반복 루프 없이 상수 시간 $O(1)$으로 동작하도록 **4단계 이진 범위 축소 및 Padé `[2/2]` 유리 근사(`ln_q16_approx`)**로 구현하였다. 입력 $x \in \mathbb{N}$(Q16 표현)에 대해 $x \le Q$($Q = 2^{16}$)이면 $0$을 반환하고, $x > Q$이면 $m_0 = \min(x, 2^{32}-1)$로 상한을 고정한 뒤 4개의 고정 조건부 비트 시프트($\ge 2^{24}$ 시 $\gg 8$, $\ge 2^{20}$ 시 $\gg 4$, $\ge 2^{18}$ 시 $\gg 2$, $\ge 2^{17}$ 시 $\gg 1$)를 순차 적용하여 가수 $m \in [2^{16}, 2^{17}-1]$와 지수 $k \in [0, 15]$로 정규화한다. 이어 소수부 $f = m - Q \in [0, 65535]$에 대해 $\ln(1 + u) \approx \frac{3u(2+u)}{6 + 6u + u^2}$($u = f/Q$)의 2차 대각 Padé `[2/2]` 근사를 정수 나눗셈으로 평가한다.

$$
\widehat{\ln}_{\text{Q16}}(x) = k \cdot \lfloor 2^{16} \ln 2 \rfloor + \left\lfloor \frac{3 f (2Q + f) Q}{6Q^2 + 6Qf + f^2} \right\rfloor = k \cdot 45426 + \left\lfloor \frac{3 f (2Q + f) Q}{6Q^2 + 6Qf + f^2} \right\rfloor
\tag{10}
$$

식 (10)에서 분자 최대값은 $3 \cdot 65535 \cdot 196607 \cdot 65536 \approx 2.53 \times 10^{15} \ll 2^{64}$, 분모 최소값은 $6Q^2 = 2.58 \times 10^{10} > 0$이므로 정수 오버플로우와 0 나눗셈이 원천 배제된다. 또한 `compute_tail_time_us` 전체 2단계 파이프라인을 배정밀도 부동소수점(`f64`) 참조 구현과 4,000개 이상의 격자 조합에서 전수 대조한 결과, **최대 절대 오차는 `32.45 µs` (`32.448 µs`)**로 IEEE 802.11의 DIFS 시간(34 $\mu\text{s}$) 1회 미만 수준이며 시뮬레이션 성능에 미치는 영향은 무시할 수 있다.

나아가 수치 테스트만으로 놓칠 수 있는 극단 경계값(`u64::MAX`, `bi=0`, 역전된 `t_min > t_max`, 시계 역전 `t_now < t_last_dl` 등)에서의 안전성과 수학적 불변식을 기계적으로 보증하기 위해, `crates/dart_kernel` 전체를 Lean 4 [5] 기반 Rust 정형 검증기인 **Google Anneal (`v0.2.0-alpha.19`, MIR Profile v1)** [6]로 검증하였다. Profile v1 호환을 위해 커널에는 구조체·열거형·참조·슬라이스·루프·내부 함수 호출(`TerminatorKind::Call`)을 일절 배제하고 순수 스칼라(`u64`, `u8`, `bool`)와 `macro_rules!` 전개만 사용하였다. WSL2 Ubuntu-24.04 환경의 Tier 1 격리 샌드박스(`linux_bwrap`)에서 전체 크레이트 검증(`scope: crate`)을 수행한 결과, **필수 크레이트 바디 36/36개(공개 함수 8/8개 + 상수·생성 바디 28개) 전부가 오염 없이 `[OK] CRATE VERIFIED`** 판정을 획득하였다(`taint_reasons = []`, `spec_warnings = []`, `0 sorry`, 소요 시간 166.1초). 특히 158개 기본 블록과 381개 MIR 지역 변수를 갖는 `compute_tail_time_us`의 경우, 청크 분할 심볼릭 실행(`MirExec.lean`)과 모듈 분리(`F6a_Step2.lean`, `F6_TailTime.lean`)를 적용하여 독립 제2 검증 커널 **`con-ron`**의 **4,664개 커널 선언 리플레이**를 완전 통과하였다. 검증에 사용된 공리는 Lean 4 표준 코어 공리(`[Classical.choice, Quot.sound, propext]`)로 한정되며, 최종 증명서(`receipt.json`)에 기록된 `src/lib.rs`의 SHA-256 해시(`27f4b47a…46290`)는 IV장 시뮬레이터가 직접 호출하는 커널 소스와 비트 단위로 일치한다.

표 3은 Anneal을 통해 전제조건 없는 전체 `u64`/`u8`/`bool` 도메인에서 기계 검증된 8개 공개 함수의 불변식 계약을 요약한 것이다. 아울러 본 검증은 Anneal Stage-0 Alpha의 4가지 신뢰 컴퓨팅 기반(TCB) 가정—(1) 고정 `rustc` 컴파일러의 MIR 캡처 충실성, (2) 실험적 포인터-프리 MIR 의미론 모델의 정확성, (3) Lean 4 커널 및 허용 기초 라이브러리의 건전성, (4) 무결한 컴파일·검증 실행 환경—을 전제로 하며, 소스-최종 배포 바이너리 간 대응 검증은 향후 과제 범위로 명시한다.

**표 3. Google Anneal 전체 크레이트 정형 검증 대상 함수(8/8) 및 기계 검증 불변식 요약**  
**Table 3. Summary of all 8 formally verified kernel functions and machine-checked invariants via Google Anneal.**

| MIR 바디 | 커널 공개 함수 (`crates/dart_kernel`) | 전 도메인 기계 검증 불변식 (무-UB·종결성·수학적 계약) |
| :---: | :--- | :--- |
| `body_0` | `compute_t_rem_proj` | `bi=0 → 0`; `bi>0 → 1 ≤ ret ≤ bi` 및 정확한 모듈러 TBTT 합동 `(t_now + ref_off + ret) % bi = 0` |
| `body_1` | `compute_w_tbtt_q16` | 2차 비콘 리스크 범위 `16384 ≤ ret ≤ 65536` (`[0.25, 1.00]` Q16) 및 `t_rem_proj`에 대한 단조 증가 |
| `body_2` | `ln_q16_approx` | `x ≤ 65536 → 0`, 전역 상계 `ret ≤ 16 × 45426`, 16개 옥타브 경계 전체에 걸친 전역 단조 증가 |
| `body_3` | `compute_tail_time_with_weight_us` | 안전 경계 `min(t_min, t_max) ≤ ret ≤ max(t_min, t_max)` 및 `beta`, `kappa`, `w` 3축 독립 단조성 |
| `body_4` | `compute_tail_time_us` | 158 BBs / 381 locals 전체 2단계 TBTT 위상 정렬 정확 일치 및 `[min(t_min, t_max), max(t_min, t_max)]` 경계 보장 |
| `body_5` | `update_beta_miad` | 불변 경계 `lo ≤ ret ≤ hi`, `tim_set=true` 시 상한 미만 엄격 증가(`beta < ret`), `tim_set=false` 시 단조 감소 |
| `body_6` | `next_phase_on_ul` | `DOZE`/`BEACON_POLL` 신규 UL(DNS/SYN) CAM 즉시 진입, `W_ack` 이내 직후 Pure ACK 필터링, CAM 내 타이머 비리셋, `t_now < t_last_dl` 무언더플로우 |
| `body_7` | `should_defer_sleep_to_beacon` | `bi=0 → false`; `bi>0 → (ret = true ↔ bi - (t_exp % bi) ≤ t_be)` 손익분기 가드 정확 동치 |

---

## IV. 성능평가

### 1. 실험 환경 명세

제안 기법과 비교군을 동일 조건에서 정밀하게 평가하기 위해 Rust 기반 이산 사건 시뮬레이터(`crates/dart_sim`)와 Python 3(`matplotlib`) 기반 시각화 파이프라인(`scripts/plot.py`)을 구축하였다. 시뮬레이터는 외부 난수·병렬 라이브러리 의존성 없이 결정론적 PRNG(`SplitMix64`+`Xoshiro256++`)와 `(timestamp_us, priority, seq_id)` 키 기반 최소 힙 이벤트 큐로 동작하며, 동일 시각에 발생하는 이벤트를 `RadioPhaseDone → Packet/SessionArrival → PreTbtt/Tbtt → TailTimerExpire` 순으로 결정론적으로 처리한다. 특히 DART-PSM 및 모든 Ablation 변형 모델은 별도의 부동소수점 근사식을 재구현하지 않고 III.3에서 Google Anneal로 정형 검증한 `crates/dart_kernel` 함수를 직접 호출하므로, 기계 검증된 커널 로직과 시뮬레이션 실행 로직이 100% 동일하다.

전력 모델 편향에 따른 과적합을 배제하기 위해 두 종의 실측 기반 Wi-Fi 라디오 전력 프로파일을 교차 적용하였다. 주 모델로는 스마트폰 통합 IEEE 802.11n/ac SoC 실측 연구(Saha et al., INFOCOM 2015) [14]에 기반한 저전력 수면 프로파일($P_{\text{sleep}} = 10\text{ mW}$, $P_{\text{idle}}/P_{\text{sleep}} = 30$)을 사용하였고, 교차 검증 모델로는 ns-3 에너지 프레임워크(`WifiRadioEnergyModel`) [15]의 표준 기반이 된 IEEE 802.11n NIC 실측 연구(Halperin et al., HotPower 2010) [16] 프로파일($P_{\text{sleep}} = 100\text{ mW}$, $P_{\text{idle}}/P_{\text{sleep}} = 8.2$)을 적용하였다. 두 모델 모두 CAM↔Doze 하드웨어 전환 시간(수면 진입 $1\text{ ms}$, 기상 PLL/RF 안정화 $2\text{ ms}$)과 전환 전력($P_{\text{tr}}$), 제어 프레임 에어타임(Beacon $1.0\text{ ms}$, Null $60\;\mu\text{s}$, PS-Poll $56\;\mu\text{s}$, MAC ACK $44\;\mu\text{s}$, SIFS $16\;\mu\text{s}$, DIFS+평균 백오프 $102\;\mu\text{s}$), 그리고 매 비콘의 CSMA/CA 지연 지터 $\text{Uniform}(0, 2\text{ ms})$을 명시적으로 모델링하였다. 표 4는 두 전력 프로파일과 워크로드 생성 파라미터를 요약한 것이다.

**표 4. 시뮬레이션 전력 프로파일(Saha 2015 / Halperin 2010) 및 워크로드 파라미터**  
**Table 4. Simulation radio power profiles (Saha 2015 / Halperin 2010) and workload parameters.**

| 범주 | 파라미터 | 값 / 설정 |
| :--- | :--- | :--- |
| **주 전력 모델** (Saha 2015 [14]) | $P_{\text{tx}},\; P_{\text{rx}},\; P_{\text{idle}},\; P_{\text{sleep}},\; P_{\text{tr}}$ | `550 / 400 / 300 / 10 / 250 mW` ($T_{\text{be}} = 3.77\text{ ms}$) |
| **교차 전력 모델** (ns-3 [15], Halperin 2010 [16]) | $P_{\text{tx}},\; P_{\text{rx}},\; P_{\text{idle}},\; P_{\text{sleep}},\; P_{\text{tr}}$ | `1140 / 940 / 820 / 100 / 600 mW` ($T_{\text{be}} = 3.34\text{ ms}$) |
| **MAC·전환 타이밍** | $\text{BI}$, $t_{\text{s2d}}$, $t_{\text{d2a}}$, PHY 전송률, 비콘 지터 | `102.4 ms`, `1 ms`, `2 ms`, `54 Mbps`, $\text{Uniform}(0, 2\text{ ms})$ |
| **스트림 1: 대화형 웹 (Closed-Loop)** | 50 세션 (간격 $12\text{–}20\text{ s}$, 총 시뮬레이션 $\approx 810.8\text{ s}$) | DNS(70B/180B) → SYN(60B/60B) → HTML(4–10 segs) → 내장 객체 2–4 라운드(3–10 segs, 1400B); 서버 RTT $\text{LogNormal}(\text{median}=35\text{ ms}, \text{CV}=0.25)$; 2 seg당 52B Pure ACK(1.5 ms QuickACK) |
| **스트림 2: 백그라운드 푸시 (Open-Loop)** | 지수 분포 도착 간격 (기본 평균 $8\text{ s}$, 고빈도 $2\text{ s}$) | 단발성 DL `180–320 B` (WAN OWD `15–25 ms`) + 수신 후 동적 52B Pure ACK |
| **스트림 3: 서버 주도 버스트 (Open-Loop)** | 지수 분포 도착 간격 (평균 $30\text{ s}$, $\approx 26.4$회/런) | `3–6` 세그먼트(`1200 B`, 세그먼트 IAT `1–10 ms`) — Option B 지터 분할 스트레스 |

### 2. 비교군 명세

제안 기법의 절대 효율과 각 구성 요소의 독립 기여도를 검증하기 위해 총 8개 정책을 동일 조건에서 비교하였다.
- **기준 모델 4종:** 지연 하한 및 전력 상한 기준선인 **`CAM`**(상시 활성), IEEE 802.11 표준 절전 기준선인 **`Static_PSM`**(비콘 `TIM=1` 시 `More Data=0`이 될 때까지 연속 `PS-Poll` 수행, UL 송신 시 `PM=1` 유지), 그리고 상용 스마트폰 대표 구현인 고정 Tail Time **`APSM_100ms`** 및 **`APSM_200ms`**(`TIM=1` 또는 UL 발생 시 즉시 `Null(PM=0)`로 CAM 진입, 고정 타이머 만료 후 `Null(PM=1)` 복귀).
- **제안 모델 및 Ablation 3종:** 전체 기법인 **`DART_PSM`**($\kappa = 150\text{ ms}$, `OneSigma`, $L_{\text{th}}=56\text{ B}$, $W_{\text{ack}}=5\text{ ms}$)에서 핵심 메커니즘을 하나씩 제거한 3종 변형 모델을 추가하였다. **`DART_no_EntryGate`**는 Option B 입구 게이트를 제거해 `TIM=1` 시 즉시 CAM에 진입한다. **`DART_no_TBTT`**는 2단계 TBTT 위상 정렬과 $T_{\text{be}}$ 가드를 제거하되, 젠센 부등식으로 인한 평균 마진 왜곡을 원천 차단하기 위해 $W \sim \text{Uniform}(0.25, 1)$의 정확한 기하평균 가중치 $w_{\text{geom}} = 0.58397$을 고정 적용하여 순수한 위상 동적 분배 효과만을 공정하게 분리한다. **`DART_no_MIAD`**는 MIAD 피드백을 비활성화하고 $\beta = 1.0$을 고정한다.

### 3. 실험 제약 사항 명세

실험의 내적 타당성을 보장하기 위해 시뮬레이터는 모든 실행에서 세 가지 자동 무결성 검사(Sanity Check)를 `assert`로 강제한다. 첫째, 폐루프(Closed-Loop) 웹 브라우징에서 지연이 긴 `Static_PSM`이 더 적은 세션을 처리해 에너지가 과소평가되는 불공정을 막기 위해 50개 웹 세션의 시작 시각을 12–20초 간격으로 사전 스케줄링(Scheduled Start)하고 `이전 세션 종료 시각 < 다음 세션 시작 시각` 비겹침을 검증하였다. 둘째, 매 시드(20개 독립 시드)마다 8개 비교군 전체가 정확히 동일한 50개 웹 세션, 동일한 총 다운링크·업링크 패킷 수, 동일한 총 데이터 바이트, 동일한 시뮬레이션 기간($T_{\text{horizon}} \approx 810.8\text{ s}$)을 처리했음을 자동 검증하였다. 셋째, 라디오 5개 상태의 누적 시간이 $t_{\text{tx}} + t_{\text{rx}} + t_{\text{idle}} + t_{\text{sleep}} + t_{\text{tr}} = T_{\text{horizon}}$을 `0 µs` 오차로 보존함을 전 시드·전 모델에서 확인하였다.

반면 본 시뮬레이션은 다음과 같은 추상화 제약을 가진다. 단일 AP–단일 STA로 구성된 무충돌 BSS를 가정하므로 다중 단말 혼잡에 따른 백오프 폭증이나 패킷 손실·재전송은 명시적으로 모델링하지 않았으며(단, 비콘 경쟁 지터 $\text{Uniform}(0, 2\text{ ms})$만 반영), 물리계층 전송률은 54 Mbps로 고정하였다. 또한 전송 계층 헤더를 해석하지 않는 순수 MAC 길이 임계치($L_{\text{th}}=56\text{ B}$) 정책 특성상, `W_ack` 창 내에서 우연히 발생하는 56바이트 이하의 초소형 활성 업링크는 오분류 가능성이 존재한다.

### 4. 평가 시나리오 및 데이터 명세

평가는 4개 실험군(각 20개 독립 시드)으로 구성하였다.
1. **실험 1 (메인 비교 및 전력 프로파일 교차 검증):** 표 4의 기본 혼합 워크로드($\text{CV}=0.25$, 푸시 평균 8 s, 서버 버스트 평균 30 s)에서 8개 정책 전체를 Saha 2015 [14] 및 Halperin 2010 [16] 전력 프로파일로 교차 실행하였다.
2. **실험 2 (Ablation 및 대응 표본 통계 검정):** 동일 20개 시드 쌍에 대해 `DART_PSM`과 주요 비교군(`APSM_100ms`, `APSM_200ms`, `no_EntryGate`, `no_TBTT`, `no_MIAD`) 간 지표별 차이의 평균·95% 신뢰구간(CI) 및 양측 대응 표본 t-검정($\text{df}=19$) $p$-값을 산출하였다.
3. **실험 3 (파라미터 민감도 및 파레토 분석):** 고정 A-PSM Tail Time($20, 50, 100, 150, 200\text{ ms}$) 스윕과 DART-PSM 단일 노브 $\kappa \in \{10, 20, 40, 60, 100, 150, 250\}\text{ ms}$ 스윕의 에너지-지연 파레토 경계를 비교하였다.
4. **실험 4 (스트레스 및 엣지 케이스 검증):** 서버 RTT 변동 계수를 $\text{CV} \in \{0.15, 0.35, 0.60\}$로 변화시킨 고지터 스트레스 테스트, 3개 트래픽 레짐(`normal_mixed_bg8s`, `heavy_bg_push_2s`, `high_jitter_cv060`)에서의 20-시드 평균 $\beta(t)$ 수렴 궤적 추적, 그리고 TCP Delayed ACK(`40 ms`) 환경에서의 $W_{\text{ack}} \in \{5, 45\}\text{ ms}$ 민감도 및 $L_{\text{th}} \in \{56, 100\}\text{ B}$ 비교 실험을 수행하였다.

### 5. 평가 지표

절전 성능과 응답성 간 트레이드오프를 왜곡 없이 평가하기 위해 여섯 가지 지표를 선정하였다.
- **평균 소비 전력(mW) 및 상태별 에너지 분해(J):** 총 에너지 $E_{\text{total}} = E_{\text{tx}} + E_{\text{rx}} + E_{\text{idle}} + E_{\text{sleep}} + E_{\text{tr}}$ 중 유휴 청취($E_{\text{idle}}$)와 전환 에너지($E_{\text{tr}}$)의 비중을 분리 평가한다.
- **종단 간 지연(E2E Delay, ms) 및 꼬리 지연(p95, p99):** 서버/WAN 지연과 MAC PSM 버퍼링 지연을 합산한 전체 다운링크 패킷 지연의 평균과 95th·99th 백분위수를 측정하여 조기 수면으로 인한 TBTT 지연 폭증 억제 여부를 검증한다.
- **웹 페이지 로딩 시간(PLT, ms) 및 Goodput(kbps):** 50개 폐루프 웹 세션의 DNS 질의 시작부터 마지막 내장 객체 수신 완료까지 걸린 평균 시간과 유효 처리율을 측정한다.
- **에너지-지연 곱($\text{EDP}_{\text{E2E}}$, $\text{EDP}_{\text{PLT}}$, $\text{J}\cdot\text{s}$):** PSM 버퍼링 지연만 곱할 경우 CAM의 EDP가 0에 수렴하는 왜곡을 방지하기 위해, 실제 종단 간 평균 지연 및 평균 PLT를 총 에너지와 곱한 $\text{EDP}_{\text{E2E}} = E_{\text{total}} \cdot \bar{D}_{\text{E2E}}$ 및 $\text{EDP}_{\text{PLT}} = E_{\text{total}} \cdot \overline{\text{PLT}}$를 핵심 종합 지표로 채택하였다.
- **Null Frame 전송 횟수:** CAM↔PSM 상태 전환 제어 오버헤드 및 잦은 토글링(Thrashing) 방지 여부를 측정한다.
- **통계적 유의성:** 모든 평균치에 20-시드 95% CI를 병기하고, 동일 시드 간 짝지은 차이($\Delta_i = X_{A,i} - X_{B,i}$)에 대한 대응 표본 t-검정 $p$-값으로 개선의 우연성 여부를 판별하였다.

### 6. 제안 기법의 성능 평가 결과

#### 가. 초기 설계 진단(v1.1 → v1.2)과 핵심 파라미터 검증

초기 설계안(v1.1)의 단위 테스트와 Ablation 진단 과정에서 세 가지 실전 병목이 발견되어 v1.2로 정교화하였다. 첫째, 초기에 $L_{\text{th}} = 100\text{ B}$로 설정했을 때 DNS 응답 직후 `CAM_DL_BURST` 상태에서 송신되는 `60 B` TCP SYN(및 CAM 내 `70 B` DNS 질의)이 Pure ACK로 오분류되어 `CAM_UL_WAIT`로 전환·타이머를 갱신하지 못했고, 이로 인해 조기 수면율이 11.8%에서 34.4%로 급증하며 평균 PLT가 344.41 ms에서 395.79 ms로 **`+51.38 ms` 악화**되고 $\beta$가 상한(3.96)에 포화되었다(보조 민감도 실험). 이를 $L_{\text{th}} = 56\text{ B}$로 조여 52 B IPv4+TS Pure ACK만 정밀 차단함으로써 PLT 손실을 완전히 해소하였다. 둘째, 기준선을 $\mu_s$ 중앙값에 두고 TBTT 가중치 하한 없이 단일 단계로 투영한 초기 수식은 위상 지연과 2차 비콘 래핑을 유발했으나, v1.2의 `OneSigma` 기준선, 2단계 TBTT 위상 정렬, 그리고 $w_{\min} = 0.25$ 하한으로 꼬리 지연 스파이크를 억제하였다. 셋째, MIAD 계수를 $\gamma_{\text{up}}=6/5$, $\delta_{\text{down}}=20/1024$로 재교정하여 정상 환경의 $\beta$ 포화 현상을 제거하였다.

#### 나. $\kappa$ 파레토 경계 및 MIAD 기반 저민감도 특성

그림 2는 고정 A-PSM(20–200 ms)과 DART-PSM($\kappa = 10\text{–}250\text{ ms}$)의 평균 전력 대 평균 E2E 지연 및 웹 PLT 파레토 곡선을 비교한다. 고정 A-PSM은 Tail Time을 20 ms로 줄이면 전력은 28.16 mW로 낮아지나 조기 수면 폭증으로 평균 E2E 지연이 44.56 ms, PLT가 562.93 ms, Null Frame이 847.0회로 악화되어 $\text{EDP}_{\text{E2E}}$(`1.0175 J·s`)가 오히려 `Static_PSM`(`0.9172 J·s`)보다 나빠진다. 반면 DART-PSM 기본 설정($\kappa = 150\text{ ms}$, 별표)은 `APSM_50ms`(32.60 mW, E2E 24.25 ms, PLT 350.51 ms) 대비 **전력(-8.1%)과 지연(-1.7%), PLT(-1.7%), p95(-13.1%) 모든 축에서 엄격한 파레토 지배(Strict Pareto Dominance)**를 달성하며, 고정 A-PSM 곡선 전체의 좌하단에 새로운 파레토 프론티어를 형성한다.

주목할 점은 그림 2 우상단 확대 인셋(Zoom-in Inset)에서 확인되는 극도로 낮은 $\kappa$ 민감도이다. $\kappa$를 10 ms에서 250 ms까지 25배 변화시켜도 DART-PSM의 평균 전력은 `29.47–29.99 mW`(폭 0.52 mW, 1.8%), 특히 $\kappa \in [60, 250]\text{ ms}$ 구간에서는 전력 폭 `0.07 mW`, E2E 폭 `0.38 ms`, $\text{EDP}_{\text{E2E}}$ `0.5846–0.5766 J·s` 내에 촘촘히 수렴한다. 이는 작은 $\kappa$가 주어지면 MIAD가 자동으로 $\beta$를 상향 보정($\kappa=10\text{ ms}$ 시 $\beta=3.97$, $60\text{ ms}$ 시 $3.64$, $150\text{ ms}$ 시 $1.93$, $250\text{ ms}$ 시 $1.09$)하여 식 (4)의 곱 $\beta \cdot \kappa$를 자율적으로 보상하기 때문이다. 기본값 $\kappa = 150\text{ ms}$는 정상 환경에서 $\beta = 1.93$으로 상한(4.0) 대비 충분한 적응 여유를 남기는 최적 균형점으로 작동한다.

![고정 A-PSM과 DART-PSM의 kappa 스윕 에너지-지연 파레토 곡선 비교](../figures/fig2_pareto_kappa.pdf)

**그림 2. 고정 A-PSM과 DART-PSM의 $\kappa$ 스윕 에너지-지연 파레토 곡선 비교**  
**Fig. 2. Energy-delay Pareto curve comparison between fixed A-PSM and DART-PSM $\kappa$ sweep.**

#### 다. 구성 요소별 Ablation 분석 및 Entry Gate × MIAD 시너지

그림 3은 3종 Ablation 모델의 p95/p99 꼬리 지연, Null Frame 횟수, 수렴된 최종 $\beta$를 비교한 결과이다. 가장 두드러진 발견은 **Entry Gate와 MIAD 간의 구조적 시너지**이다. Option B 입구 게이트를 제거한 `DART_no_EntryGate`는 단발성 백그라운드 푸시마다 CAM에 진입해 Null Frame이 142.85회에서 383.90회로 **+168.7% 급증**(입구 게이트 적용 시 `DART_no_EntryGate` 대비 **-62.8%** 절감, $p < 10^{-17}$)할 뿐만 아니라, 단발성 푸시 직후 타이머가 만료돼 잠든 뒤 다음 비콘에서 `TIM=0`이 반복 관찰되면서 MIAD 피드백을 오염시켜 **안전 가중치 $\beta$를 1.93에서 0.46으로 붕괴**시켰다. 붕괴된 $\beta$가 정작 중요한 포그라운드 웹 요청의 Tail Time까지 과도하게 축소시켜, `DART_no_EntryGate`는 평균 전력(+0.29 mW, $p < 10^{-12}$)과 함께 **p95 지연(+12.70 ms, $p < 10^{-10}$), p99 지연(+4.93 ms, $p < 10^{-4}$), PLT(+9.43 ms, $p < 10^{-8}$)까지 동반 악화**되었다. 즉, Option B 입구 게이트는 단순한 백그라운드 유휴 청취 차단을 넘어 온라인 MIAD 피드백의 신호 대 잡음비를 보호하는 핵심 전제 조건으로 기능한다.

한편 Option B의 잠재적 엣지 케이스인 서버 주도 다중 패킷 버스트의 지터 분할(`More Data=0`으로 첫 세그먼트만 수신 후 두 번째 세그먼트가 다음 비콘으로 지연)은 전체 시뮬레이션(평균 26.4개 서버 버스트) 중 **평균 1.35회($\approx 5.1\%$)**에 그쳐 `Static_PSM`(1.40회)과 동등하며 전체 PLT에 미치는 영향은 미미하였다. 또한 `DART_no_MIAD`($\beta=1.0$ 고정) 대비 전체 `DART_PSM`은 기본 지터($\text{CV}=0.25$)에서도 평균 전력 증가가 0.03 mW에 불과한 반면 p95 지연을 `-3.60 ms`($p = 0.0026$), p99 지연을 `-2.25 ms`($p = 0.0018$), Null Frame을 `-4.4%`($p = 0.0056$), $\text{EDP}_{\text{E2E}}$를 `-0.8%`($p = 0.0050$) 유의하게 개선하였다.

기하평균 가중치($w_{\text{geom}}$)로 공정 매칭된 `DART_no_TBTT` 대비 `DART_PSM`의 2단계 TBTT 위상 정렬 효과는 지터 수준에 따라 뚜렷한 차이를 보였다. 저지터 기본 환경($\text{CV}=0.25$)에서는 동일 전력 수준(29.96 vs 29.95 mW)에서 p95 `-1.00 ms`($p=0.267$), p99 `-1.31 ms`($p=0.125$), PLT `-0.87 ms`($p=0.082$)의 일관된 방향성 개선을 보였으나 20-시드 대응 표본 검정상 통계적 유의 수준($p<0.05$)에는 도달하지 않았다. 그러나 조기 수면 위험이 본격화되는 **고지터 환경($\text{CV}=0.60$)에서는 동일 전력(+0.02 mW, $p=0.137$ 비유의)을 유지하면서도 평균 E2E(`-0.17 ms`, $p=0.0061$), p95(`-1.71 ms`, $p=0.0201$), p99(`-3.90 ms`, $p=0.0198$), PLT(`-2.15 ms`, $p=0.0026$), $\text{EDP}_{\text{E2E}}$($p=0.0051$), $\text{EDP}_{\text{PLT}}$($p=0.0020$) 등 지연·EDP 핵심 지표 전부에서 통계적으로 유의한 우위**를 입증하였다. 이는 TBTT 위상 정렬이 평균 에너지를 늘리지 않으면서도 고위험 위상 구간에 마진을 집중 재배분해 꼬리 지연을 방어함을 정량적으로 확인해 준다.

![Ablation 모델별 꼬리 지연(p95/p99) 및 Null Frame 오버헤드 비교](../figures/fig3_ablation.pdf)

**그림 3. Ablation 모델별 꼬리 지연(p95/p99) 및 Null Frame 오버헤드 비교**  
**Fig. 3. Comparison of p95/p99 tail latency and Null Frame overhead across ablation variants.**

#### 라. 고지터 스트레스, $\beta(t)$ 수렴 궤적 및 TCP Delayed ACK 보조 검증

그림 4(a)는 서버 RTT 변동 계수 $\text{CV} \in \{0.15, 0.35, 0.60\}$ 변화에 따른 꼬리 지연 추이를 나타낸다. 매우 안정적인 저지터 구간($\text{CV}=0.15$)에서는 `DART_no_MIAD`($\beta=1.0$)의 조기 수면율이 5.3%로 MIAD 평형 목표($q_{\text{eq}} \approx 8.9\%$)보다 낮기 때문에, MIAD가 $\beta$를 `0.53`까지 낮춰 전력을 소폭 절감(-0.07 mW)하는 대신 p95가 `59.94 ms`에서 `63.72 ms`로 소폭 증가하는 경미한 교차점($\text{EDP}_{\text{E2E}}$ 0.5640 vs 0.5679, +0.7%)이 관찰되었다. 반면 지터가 커질수록 MIAD의 방어력이 극대화되어, $\text{CV}=0.60$에서 `DART_no_MIAD`는 조기 수면율 30.4%, p95 `108.76 ms`, p99 `169.16 ms`로 급격히 무너진 데 반해 `DART_PSM`은 조기 수면율을 18.7%로 억제하며 **p95를 `-15.31 ms`(-14.1%, $p < 10^{-9}$), p99를 `-11.26 ms`(-6.7%, $p = 0.0012$), Null Frame을 `-26.3%`($p < 10^{-14}$), $\text{EDP}_{\text{E2E}}$를 `-4.7%`($p < 10^{-10}$)** 개선하였다.

그림 4(b)는 3개 트래픽 레짐에서의 20-시드 평균 $\beta(t)$ 및 95% CI 수렴 궤적을 보여준다. 기본 혼합 환경(`normal_mixed_bg8s`)에서는 $\beta(t)$가 상한(4.0)에 붙지 않고 **`1.93 ± 0.38`**에서 안정적으로 비포화 수렴한다. 백그라운드 푸시 빈도를 4배 높인 `heavy_bg_push_2s`에서는 조기 수면 직후 우연히 도착한 푸시가 `TIM=1`을 유발하는 확률이 증가해 $\beta(t)$가 **`3.29 ± 0.36`**으로 상승하나 여전히 포화 없이 제어 범위를 유지한다. 고지터 환경(`high_jitter_cv060`)에서는 정상 환경 대비 **`+100.5%` 상승한 `3.86 ± 0.07`**로 신속히 적응하여 지터 변화에 대한 온라인 피드백 민감도를 입증하였다.

한편 TCP Delayed ACK(`40 ms`) 보조 실험에서는 기본 $W_{\text{ack}} = 5\text{ ms}$ 설정이 40 ms 지연 ACK를 신규 업링크로 오인해 Null Frame(`286.40회`)과 전력(`31.47 mW`)을 증가시키고 $\beta$를 `0.49`로 하락시켰으나, 그럼에도 `APSM_100ms`(`36.83 mW`, $\text{EDP}_{\text{E2E}} = 0.6837\text{ J·s}$) 대비 전력 `-14.6%`, $\text{EDP}_{\text{E2E}}$ `-7.1%`(`0.6353 J·s`) 우위를 유지하였다. 또한 $W_{\text{ack}}$를 `45 ms`로 확장할 경우 기본 QuickACK 환경과 동일한 최적 성능(`29.96 mW`, Null `142.85회`, p95 `67.76 ms`, $\beta = 1.93$, $\text{EDP}_{\text{E2E}} = 0.5790\text{ J·s}$)이 100% 복원됨을 확인하였다.

![고지터 스트레스 지연 변화 및 트래픽 레짐별 beta(t) 20-시드 수렴 궤적](../figures/fig4_stress_and_beta.pdf)

**그림 4. 고지터 스트레스 지연 변화 및 트래픽 레짐별 $\beta(t)$ 20-시드 수렴 궤적**  
**Fig. 4. Tail latency under high-jitter stress and 20-seed $\beta(t)$ convergence trajectories across traffic regimes.**

### 7. 비교군과의 비교 실험 결과

그림 5와 표 5는 Saha 2015 [14] 및 Halperin 2010 [16] 두 전력 프로파일에서 메인 비교군 5종(`CAM`, `Static_PSM`, `APSM_100ms`, `APSM_200ms`, `DART_PSM`)의 20-시드 평균 성능, 95% CI, 그리고 대응 표본 t-검정 결과를 종합한 것이다.

Saha 2015 스마트폰 SoC 모델에서 `CAM`은 평균 E2E 지연 `19.48 ms`, PLT `335.32 ms`로 최단 지연을 보이지만 총 에너지 `244.09 J` 중 98.6%(`240.71 J`)를 유휴 청취로 소모한다(평균 전력 `301.06 mW`). `Static_PSM`은 평균 전력을 `24.68 mW`로 최소화하지만, 비콘 단위 버퍼링과 1,635.7회의 `PS-Poll` 교환으로 인해 평균 E2E 지연이 `45.84 ms`, 평균 PLT가 `597.96 ms`로 급증하여 대화형 웹 체감 품질과 Goodput(`491.1 kbps`)이 심각하게 저하된다.

상용 `APSM_100ms`와 `APSM_200ms`는 평균 PLT를 `337.18 ms` / `337.16 ms`로 `CAM` 수준에 근접시키지만, 총 에너지(`28.81 J` / `33.52 J`) 중 유휴 청취 비중이 각각 42.7%(`12.30 J`)와 51.5%(`17.25 J`)에 달하며 Null Frame 전환도 289.25회 / 279.75회 발생한다. 이에 반해 **DART-PSM은 유휴 청취 에너지를 `7.41 J`로 감축하여 `APSM_100ms` 대비 `-39.8%`, `APSM_200ms` 대비 `-57.1%` 절감**하였고($p < 10^{-22}$), 전체 평균 전력을 `29.96 mW`로 낮춰 각각 **`-15.7%` / `-27.6%`** 절감하였다. 동시에 Option B 입구 게이트로 단발성 푸시의 CAM 진입을 원천 차단하여 **Null Frame 전송 횟수를 `142.85회`로 `-50.6%` / `-48.9%` 감축**하였다($p < 10^{-14}$).

이러한 절감의 대가로 발생하는 지연 증가는 평균 E2E 지연 `+0.91 ms`(`+4.0%`, `22.93 → 23.84 ms`), 평균 PLT `+7.23 ms`(`+2.1%`, `337.18 → 344.41 ms`), p95 지연 `+8.30 ms`(`59.46 → 67.76 ms`), p99 지연 `+8.44 ms`(`103.42 → 111.86 ms`) 수준으로 엄격히 억제되었으며, `Static_PSM` 대비로는 평균 E2E 지연을 **`-48.0%`**, 평균 PLT를 **`-42.4%`**, p95를 **`-31.3%`** 단축하였다. 결과적으로 에너지-지연 종합 효율 지표에서 DART-PSM은 모든 비교군 중 최저값을 기록하여, `APSM_100ms`·`APSM_200ms`·`Static_PSM` 대비 **$\text{EDP}_{\text{E2E}}$를 각각 `-12.3%`, `-24.4%`, `-36.9%`**, **$\text{EDP}_{\text{PLT}}$를 각각 `-13.9%`, `-26.0%`, `-30.1%`** 개선하였다($p < 10^{-18}$).

이 같은 우위는 수면 전력이 10배 높은 Halperin 2010 / ns-3 전력 프로파일 [15], [16] 교차 검증(그림 5(b), 표 5 하단)에서도 일관되게 재현되었다. Halperin 2010에서는 바닥 수면 에너지(`75.39 J`) 비중이 커져 전체 전력 절감률의 절대 폭은 축소되지만, 유휴 청취 에너지 절감률은 `-39.8%` / `-57.1%`로 동일하게 유지되며 `APSM_100ms`·`APSM_200ms` 대비 평균 전력 **`-8.8%` / `-16.4%`**, **$\text{EDP}_{\text{E2E}}$ `-5.1%` / `-12.7%`**, **$\text{EDP}_{\text{PLT}}$ `-6.8%` / `-14.5%`**($p < 10^{-14}$) 개선을 달성하였다. 이는 DART-PSM의 이득이 특정 하드웨어 전력 파라미터에 국한되지 않고 상이한 무선랜 라디오 특성 전반에서 일반화됨을 입증한다.

![메인 5개 기법의 상태별 에너지 분해 및 전력 프로파일 교차 검증 EDP 비교](../figures/fig1_main_comparison.pdf)

**그림 5. 메인 5개 기법의 상태별 에너지 분해 및 전력 프로파일 교차 검증 EDP 비교**  
**Fig. 5. Radio-state energy breakdown and cross-profile EDP comparison across the five main schemes.**

**표 5. Saha 2015 및 Halperin 2010 환경의 20-시드 평균 성능 비교(±95% CI) 및 대응 표본 t-검정 요약**  
**Table 5. Twenty-seed mean performance comparison (±95% CI) and paired t-test summary under Saha 2015 and Halperin 2010 profiles.**

| 프로파일 | 정책 | 평균 전력 (mW) | IL 에너지 (J) | 평균 E2E (ms) | p95 / p99 (ms) | 평균 PLT (ms) | $\text{EDP}_{\text{E2E}}$ ($\text{J}\cdot\text{s}$) | $\text{EDP}_{\text{PLT}}$ ($\text{J}\cdot\text{s}$) | Null Frame (회) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Saha 2015** [14] | CAM | 301.06 ± 0.00 | 240.71 | 19.48 ± 0.15 | 47.96 / 58.59 | 335.32 ± 4.91 | 4.7547 ± 0.0534 | 81.835 ± 1.206 | 0.00 |
| | Static PSM | 24.68 ± 0.02 | 2.48 | 45.84 ± 0.11 | 98.57 / 115.40 | 597.96 ± 7.41 | 0.9172 ± 0.0085 | 11.963 ± 0.172 | 0.00 |
| | A-PSM (100 ms) | 35.54 ± 0.22 | 12.30 | 22.93 ± 0.20 | 59.46 / 103.42 | 337.18 ± 4.91 | 0.6605 ± 0.0085 | 9.713 ± 0.147 | 289.25 ± 10.78 |
| | A-PSM (200 ms) | 41.35 ± 0.39 | 17.25 | 22.83 ± 0.20 | 59.05 / 103.21 | 337.16 ± 4.92 | 0.7655 ± 0.0112 | 11.301 ± 0.174 | 279.75 ± 9.96 |
| | **DART-PSM (제안)** | **29.96 ± 0.12** | **7.41** | **23.84 ± 0.20** | **67.76 / 111.86** | **344.41 ± 5.07** | **0.5790 ± 0.0066** | **8.365 ± 0.139** | **142.85 ± 6.15** |
| | *vs. A-PSM 100/200 ms* | *-15.7% / -27.6%* | *-39.8% / -57.1%* | *+4.0% / +4.4%* | *+8.3 / +8.4 ms* | *+2.1% / +2.2%* | ***-12.3% / -24.4%*** | ***-13.9% / -26.0%*** | ***-50.6% / -48.9%*** |
| **Halperin 2010** [15], [16] | Static PSM | 132.02 ± 0.04 | 6.78 | 45.84 ± 0.11 | 98.57 / 115.40 | 597.96 ± 7.41 | 4.9070 ± 0.0468 | 63.999 ± 0.920 | 0.00 |
| | A-PSM (100 ms) | 159.33 ± 0.55 | 33.62 | 22.93 ± 0.20 | 59.46 / 103.42 | 337.18 ± 4.91 | 2.9617 ± 0.0373 | 43.548 ± 0.637 | 289.25 ± 10.78 |
| | A-PSM (200 ms) | 173.80 ± 0.97 | 47.15 | 22.83 ± 0.20 | 59.05 / 103.21 | 337.16 ± 4.92 | 3.2176 ± 0.0428 | 47.498 ± 0.682 | 279.75 ± 9.96 |
| | **DART-PSM (제안)** | **145.38 ± 0.29** | **20.25** | **23.83 ± 0.20** | **67.59 / 111.86** | **344.39 ± 5.04** | **2.8093 ± 0.0334** | **40.588 ± 0.637** | **142.85 ± 6.06** |
| | *vs. A-PSM 100/200 ms* | *-8.8% / -16.4%* | *-39.8% / -57.1%* | *+4.0% / +4.4%* | *+8.1 / +8.4 ms* | *+2.1% / +2.1%* | ***-5.1% / -12.7%*** | ***-6.8% / -14.5%*** | ***-50.6% / -48.9%*** |

*(주: 위 Saha 2015 및 Halperin 2010 환경의 `DART-PSM` vs `A-PSM 100 ms / 200 ms` 전력·IL 에너지·$\text{EDP}_{\text{E2E}}$·$\text{EDP}_{\text{PLT}}$·Null Frame 절감은 모두 20-시드 양측 대응 표본 t-검정에서 $p < 10^{-14}$로 통계적 유의성이 확인되었다. `p95 / p99` 증분 열은 `A-PSM 100 ms` 대비 기준이며, `200 ms` 대비는 Saha `+8.7 / +8.7 ms`, Halperin `+8.5 / +8.7 ms`이다.)*

---

## 결론

본 논문은 상용 스마트폰 IEEE 802.11 적응형 절전 모드(A-PSM)가 고정 Tail Time과 트래픽 국면 미구분으로 인해 겪는 유휴 청취 에너지 낭비 및 비대칭 비콘(TBTT) 지연 페널티 문제를 해결하기 위해, OS 앱 정보나 AP·PHY 수정 없이 단말 MAC 계층 단독으로 동작하는 **DART-PSM(v1.2)**을 제안하고 이를 무-FPU 고정소수점 커널로 구현 및 정형 검증하였다. DART-PSM은 (1) 비요청 단발성 다운링크(`More Data=0`)의 CAM 진입 차단 및 `W_ack` 기반 직후 Pure TCP ACK 필터링과 신규 소형 업링크 생존성 보장을 결합한 입구 게이트, (2) 기하평균 가중치 기반 2단계 TBTT 위상 정렬과 2차 비콘 리스크 하한($w_{\min}=0.25$)·하드웨어 손익분기 가드($T_{\text{be}}$)를 반영한 닫힌 동적 Tail Time, 그리고 (3) 조기 수면 직후 TIM 지시로 안전 계수 $\beta$를 자율 조절하는 온라인 MIAD 피드백을 통합한다.

20-시드 동일 작업량·시간 보존 이산 사건 시뮬레이션과 Google Anneal 기반 Lean 4 정형 검증을 통해 도출된 핵심 결론은 다음과 같다. 첫째, DART-PSM은 Saha 2015 스마트폰 전력 모델 기준 상용 A-PSM(100 ms/200 ms) 대비 평균 전력을 각각 15.7%/27.6%, 유휴 청취 에너지를 39.8%/57.1%, Null Frame 상태 전환 횟수를 50.6%/48.9% 절감하면서도 평균 PLT 증가를 2.2%(+7.3 ms) 이내로 억제하여 $\text{EDP}_{\text{E2E}}$를 12.3%/24.4%, $\text{EDP}_{\text{PLT}}$를 13.9%/26.0% 개선하였다($p < 10^{-18}$). 동일 우위는 수면 전력 비중이 큰 Halperin 2010 / ns-3 전력 프로파일 교차 검증($\text{EDP}_{\text{E2E}}$ -5.1%/-12.7%, $\text{EDP}_{\text{PLT}}$ -6.8%/-14.5%)에서도 일관되게 재현되었다. 둘째, Ablation 분석을 통해 Option B 입구 게이트가 단발성 백그라운드 푸시에 의한 MIAD 피드백 오염($\beta = 0.46$ 붕괴)을 차단하여 꼬리 지연(p95 `-12.70 ms`)과 제어 오버헤드(Null `-62.8%`)를 동시에 개선하는 **Entry Gate × MIAD 시너지**를 규명하였으며, 고지터 환경($\text{CV}=0.60$)에서 2단계 TBTT 위상 정렬과 MIAD 피드백이 동일 전력 수준에서 꼬리 지연과 EDP를 통계적으로 유의하게 방어함($p \le 0.0201$)을 확인하였다. 셋째, Q16 무루프 Padé `[2/2]` 근사(`f64` 대비 최대 오차 `32.45 µs`)를 적용한 순수 스칼라 Rust `no_std` 커널(`crates/dart_kernel`) 8개 공개 함수(전체 36/36 필수 MIR 바디)에 대해 독립 제2 커널 `con-ron`의 4,664개 선언 리플레이를 통과한 무오염 정형 검증 증명서(`[OK] CRATE VERIFIED`, `0 sorry`)를 확보함으로써 임베디드 펌웨어 수준의 수학적 안전성을 입증하였다.

연구 결과의 객관적 해석을 위해 **본 연구로 검증 가능한 범위**와 **추가 검증을 위해 필요한 실험**을 명확히 구분할 필요가 있다. 본 연구의 실험과 정형 검증으로 엄밀히 입증된 범위는 (a) 단일 BSS·고정 54 Mbps PHY 조건에서 50세션 동일 작업량·`0 µs` 시간 보존을 만족하는 MAC 상태 전이 및 에너지-지연 트레이드오프, (b) 상이한 라디오 전력 비율을 갖는 두 전력 프로파일 간의 일관된 경향성, (c) 고지터·고빈도 푸시·Delayed ACK 환경에서의 프로토콜 동역학, 그리고 (d) Anneal Stage-0 MIR 의미론 하에서 핵심 의사결정 커널 8개 함수의 전 도메인 무-UB 및 수학적 불변식 성립 여부이다. 반면 실제 상용 배포 타당성을 완결하기 위해서는 (a) 리눅스 `mac80211`/안드로이드 상용 Wi-Fi 드라이버 또는 오픈소스 펌웨어에 DART-PSM을 이식하고 전력계(Power Monitor)로 실측 전류를 계측하는 실단말 테스트베드 실험, (b) 다중 단말이 공존하는 혼잡 무선 채널에서의 CSMA/CA 충돌·재전송·전송률 적응(Rate Adaptation) 상호작용 평가, 그리고 (c) 실제 스마트폰 사용 환경에서 수집한 패킷 캡처(PCAP) 트레이스 기반 재생 평가가 추가로 필요하다.

마지막으로 본 제안 기법에는 네 가지 한계점과 향후 개선 과제가 남아 있다. 첫째, 순수 MAC 페이로드 길이 임계치($L_{\text{th}} = 56\text{ B}$)는 IPv4+Timestamp Pure TCP ACK(52 B)에 최적화되어 있으나 IPv6 환경(Pure ACK 60–72 B)이나 QUIC 소형 ACK 프레임에서는 재조정이 필요하므로, 향후 IPv6/QUIC 헤더 길이 분포를 반영한 경량 링크 계층 적응 임계치 연구가 요구된다. 둘째, TCP Delayed ACK(`40 ms`) 환경에서는 고정 $W_{\text{ack}} = 5\text{ ms}$가 지연 ACK를 오분류할 수 있음이 보조 실험에서 확인되었으므로, 단발성 다운링크 이후 소형 업링크 도착 시각 분포를 온라인으로 추적하여 $W_{\text{ack}}$를 자율 확장하는 적응형 ACK 창 기법으로 발전시킬 수 있다. 셋째, 서버 주도 다중 패킷 버스트의 약 5.1%에서 발생하는 Option B 지터 분할(첫 프레임 `More Data=0`)은 영향은 작으나, 향후 연속 버스트 빈도를 감지해 일시적으로 `BEACON_POLL` 진입 임계를 완화하는 보완이 가능하다. 넷째, 본 연구의 정형 검증은 Anneal Stage-0 Alpha의 4개 TCB 가정을 전제로 하므로, 향후 도구 성숙에 맞춰 컴파일러 생성 어셈블리·최종 배포 바이너리까지 연결하는 소스-바이너리 대응 검증(Pass 2)으로 확장할 계획이다.

---

## References

[1] IEEE Standard for Information Technology—Telecommunications and Information Exchange between Systems—Local and Metropolitan Area Networks—Specific Requirements—Part 11: Wireless LAN Medium Access Control (MAC) and Physical Layer (PHY) Specifications, *IEEE Std 802.11-2020*, pp. 1–4379, Feb. 2021. (https://doi.org/10.1109/IEEESTD.2021.9363693)

[2] A. J. Pyles, X. Qi, G. Zhou, M. Keally, and X. Liu, "SAPSM: Smart Adaptive 802.11 PSM for Smartphones," in *Proc. 2012 ACM Conf. Ubiquitous Computing (UbiComp)*, Pittsburgh, PA, USA, pp. 11–20, Sep. 2012. (https://doi.org/10.1145/2370216.2370219)

[3] J. Sheth and B. Dezfouli, "Enhancing the Energy-Efficiency and Timeliness of IoT Communication in WiFi Networks," *IEEE Internet of Things Journal*, vol. 6, no. 5, pp. 9085–9097, Oct. 2019. (https://doi.org/10.1109/JIOT.2019.2927588)

[4] J.-H. Park, Y.-J. Suh, D. Kim, H. Lee, H. Ahn, and Y. D. Park, "MILD: Minimizing Idle Listening Energy Consumption via Down-Clocking for Energy-Efficient Wi-Fi Communications," *Sensors*, vol. 25, no. 4, Art. no. 1155, Feb. 2025. (https://doi.org/10.3390/s25041155)

[5] L. de Moura and S. Ullrich, "The Lean 4 Theorem Prover and Programming Language," in *Automated Deduction – CADE 28*, LNCS vol. 12699, pp. 625–635, Jul. 2021. (https://doi.org/10.1007/978-3-030-79876-5_37)

[6] Google, "Anneal: A Lean 4-Based Formal Verifier for Rust (v0.2.0-alpha.19)," GitHub Repository, 2026. (https://github.com/google/anneal)

[7] R. Krashinsky and H. Balakrishnan, "Minimizing Energy for Wireless Web Access with Bounded Slowdown," *Wireless Networks*, vol. 11, no. 1–2, pp. 135–148, Jan. 2005. (https://doi.org/10.1007/s11276-004-4751-z)

[8] E. Rozner, V. Navda, R. Ramjee, and S. Rayanchu, "NAPman: Network-Assisted Power Management for WiFi Devices," in *Proc. 8th Int. Conf. Mobile Systems, Applications, and Services (MobiSys)*, San Francisco, CA, USA, pp. 91–106, Jun. 2010. (https://doi.org/10.1145/1814433.1814445)

[9] T. H. Lim and S. H. Rhee, "An Adaptive Power Management Scheme for WLANs using Reinforcement Learning," in *Proc. Int. Conf. Information and Communication Technology Convergence (ICTC)*, Jeju, Korea, pp. 412–415, Oct. 2019. (https://doi.org/10.1109/ICTC46691.2019.8939921)

[10] S. Szott, K. Kosek-Szott, P. Gawłowicz, J. Torres Gómez, B. Bellalta, A. Zubow, and F. Dressler, "Wi-Fi Meets ML: A Survey on Improving IEEE 802.11 Performance With Machine Learning," *IEEE Communications Surveys & Tutorials*, vol. 24, no. 3, pp. 1843–1893, 3rd Quart. 2022. (https://doi.org/10.1109/COMST.2022.3179242)

[11] IEEE Standard for Information Technology—Telecommunications and Information Exchange between Systems—Local and Metropolitan Area Networks—Specific Requirements—Part 11: Wireless LAN MAC and PHY Specifications—Amendment 1: Enhancements for High-Efficiency WLAN, *IEEE Std 802.11ax-2021*, pp. 1–767, May 2021. (https://doi.org/10.1109/IEEESTD.2021.9442429)

[12] R. Sanchez-Vital, A. Belogaev, C. Gomez, J. Famaey, and E. Garcia-Villegas, "A Primer on AP Power Save in Wi-Fi 8: Overview, Analysis, and Open Challenges," *IEEE Wireless Communications*, vol. 32, no. 6, pp. 157–164, Dec. 2025. (https://doi.org/10.1109/MCOM.004.2400486)

[13] V. Paxson, M. Allman, J. Chu, and M. Sargent, "Computing TCP's Retransmission Timer," *IETF RFC 6298*, Jun. 2011. (https://doi.org/10.17487/RFC6298)

[14] S. K. Saha, P. Deshpande, P. P. Inamdar, R. K. Sheshadri, and D. Koutsonikolas, "Power-Throughput Tradeoffs of 802.11n/ac in Smartphones," in *Proc. IEEE Conf. Computer Communications (INFOCOM)*, Hong Kong, China, pp. 100–108, Apr. 2015. (https://doi.org/10.1109/INFOCOM.2015.7218372)

[15] H. Wu, S. Nabar, and R. Poovendran, "An Energy Framework for the Network Simulator 3 (ns-3)," in *Proc. 4th Int. ICST Conf. Simulation Tools and Techniques (SIMUTools)*, Barcelona, Spain, pp. 222–230, Mar. 2011. (https://doi.org/10.4108/icst.simutools.2011.245534)

[16] D. Halperin, B. Greenstein, A. Sheth, and D. Wetherall, "Demystifying 802.11n Power Consumption," in *Proc. 2010 USENIX Workshop on Power Aware Computing and Systems (HotPower '10)*, Vancouver, BC, Canada, Oct. 2010. (https://www.usenix.org/conference/hotpower-10/demystifying-80211n-power-consumption)
