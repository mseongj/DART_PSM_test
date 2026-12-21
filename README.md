# DART-PSM v1.2 — IEEE 802.11 Adaptive PSM Research Artifact

> **방향성 및 비콘 위상 리스크 기반 단말 단독 IEEE 802.11 적응형 절전 기법(DART-PSM)의 설계와 정형 검증**  
> 영남대학교 컴퓨터공학과 데이터통신 프로젝트 | 22311972 문성재

본 저장소는 스마트폰 Wi-Fi 적응형 절전 모드(Adaptive Power Saving Mode, A-PSM)의 유휴 청취(Idle Listening) 에너지 낭비와 비대칭 TBTT 지연 페널티를 동시에 완화하는 단말 단독 MAC 기법 **DART-PSM v1.2**의 3계층 구현·검증 산출물을 포함합니다.

- **Layer 1 (`crates/dart_kernel`):** 무-FPU 임베디드 NIC 펌웨어를 상정한 `#![no_std]`·무의존성 순수 스칼라 Rust 커널(8개 공개 함수) + **Google Anneal (`v0.2.0-alpha.19`) / Lean 4 (`4.35.0`) 전체 크레이트 정형 검증** (`[OK] CRATE VERIFIED`, 36/36 필수 MIR 바디, 4,664개 독립 커널 선언 리플레이, `0 sorry`, `taint_reasons: []`)
- **Layer 2 (`crates/dart_sim`):** `dart_kernel`을 직접 호출하는 Rust 이산 사건 시뮬레이터(20-시드 동일 작업량·`0 µs` 시간 보존 자동 Sanity Check, Saha 2015 / Halperin 2010 교차 검증, Ablation 3종, $\kappa$ 파레토, 고지터·Delayed ACK 스트레스 및 대응 표본 t-검정)
- **Layer 3 (`scripts/plot.py` & `paper/draft.md`):** 300 DPI 출판용 그림 5종(PNG/PDF) 생성 스크립트 및 공식 논문 양식 기준 전체 원고

---

## 1. 폴더 구조

```text
.
├── Cargo.toml                         # Rust Workspace 매니페스트 (dart_kernel + dart_sim)
├── README.md                          # 본 재현·제출 안내 문서
├── crates/
│   ├── dart_kernel/                   # [Layer 1] 무-FPU 순수 스칼라 Rust 커널 (#![no_std], 0-dep)
│   │   ├── Cargo.toml
│   │   ├── src/lib.rs                 # 8개 핵심 결정 함수 + Q16 Padé [2/2] ln + 단위 테스트 6종
│   │   └── anneal/                    # Google Anneal (Lean 4 MIR Profile v1) 정형 검증 산출물
│   │       ├── SPEC.md                # 검증 명세 및 증명서 요약
│   │       ├── request.json           # 전체 크레이트 검증 요청 매니페스트 (scope: crate)
│   │       ├── Spec.lean              # 8개 함수 수학적 모델 및 불변식 계약
│   │       ├── Proof.lean             # 최상위 크레이트 정리 (Proof.verify)
│   │       ├── Proof/                 # MirExec.lean, F0~F5, F6a_Step2.lean, F6_TailTime.lean
│   │       └── receipt.json           # 최종 무오염 Receipt v3 증명서 ([OK] CRATE VERIFIED)
│   └── dart_sim/                      # [Layer 2] Rust 이산 사건 시뮬레이터 (0-dep)
│       ├── Cargo.toml
│       └── src/
│           ├── main.rs                # 실험 1~4 병렬 실행, CSV 출력, 단위/Sanity 테스트 5종
│           ├── mac.rs                 # IEEE 802.11 MAC/AP 버퍼/Static PSM/A-PSM/DART-PSM FSM
│           ├── policy.rs              # 8개 비교 정책 및 RFC 6298 정수 EWMA 상태
│           ├── power.rs               # Saha 2015 / Halperin 2010(ns-3) 전력 모델 및 T_be
│           ├── workload.rs            # Scheduled Start 50 웹 세션 + BG 푸시 + 서버 버스트 생성기
│           └── metrics.rs             # 에너지 분해, EDP, 95% CI, 대응 표본 t-검정, Sanity Check
├── results/                           # 시뮬레이션 출력 CSV (7종)
│   ├── exp1_main_saha2015.csv         # 실험 1: 주 전력 모델(Saha 2015) 8개 정책 20-시드 요약
│   ├── exp1_main_halperin2010.csv     # 실험 1: 교차 전력 모델(Halperin 2010) 8개 정책 20-시드 요약
│   ├── exp2_paired_stats.csv          # 실험 2: 동일 20-시드 대응 표본 t-검정 (df=19, p-value)
│   ├── exp3_kappa_pareto.csv          # 실험 3: 고정 A-PSM(20~200ms) vs DART κ(10~250ms) 스윕
│   ├── exp4_jitter_stress.csv         # 실험 4: 고지터 스트레스 (CV = 0.15, 0.35, 0.60)
│   ├── exp4_beta_trajectory.csv       # 실험 4: 3개 레짐 20-시드 평균 ± 95% CI β(t) 수렴 궤적
│   └── exp4_delayed_ack.csv           # 실험 4: TCP Delayed ACK(40ms, W_ack 5/45ms) & L_th 56/100B
├── scripts/
│   └── plot.py                        # [Layer 3] CSV → 300 DPI PNG + 벡터 PDF 그래프 5종 생성
├── figures/                           # 논문 수록용 그림 5종 (PNG 300 DPI & 벡터 PDF)
│   ├── fig5_protocol_timeline.{pdf,png}  # 그림 1 (III.1): 상용 A-PSM vs DART-PSM 동작 타임라인
│   ├── fig2_pareto_kappa.{pdf,png}       # 그림 2 (IV.6): κ 파레토 곡선 및 MIAD 저민감도 인셋
│   ├── fig3_ablation.{pdf,png}           # 그림 3 (IV.6): Ablation p95/p99 및 Entry Gate×MIAD 시너지
│   ├── fig4_stress_and_beta.{pdf,png}    # 그림 4 (IV.6): 고지터 지연 추이 및 20-시드 β(t) 궤적
│   └── fig1_main_comparison.{pdf,png}    # 그림 5 (IV.7): 에너지 분해 및 Saha/Halperin 교차 EDP
└── paper/
    └── draft.md                       # 공식 양식 준수 국문 논문 전체 초안 (HWP 이식용)
```

---

## 2. 빌드, 테스트 및 시뮬레이션 실행 (Windows / PowerShell)

### 요구 환경
- **Rust toolchain** (`cargo`, `rustc` — Edition 2021, 외부 crate 의존성 0개)
- **Python 3.13** (`matplotlib`, `numpy` — 그래프 재생성 시에만 필요)

### 2.1 단위 테스트 및 자동 Sanity Check 실행 (11/11 통과)
```powershell
cargo test --workspace
```
- `dart_kernel` (6 tests): `ln_q16_approx` 정확도·단조성, `compute_tail_time_us` v1.2 `f64` 대비 최대 오차(`32.448 µs`), `compute_t_rem_proj`/`compute_w_tbtt_q16`, MIAD 불변식, 수정된 Event 2(DNS/SYN 활성성), $T_{\text{be}}$ 가드 검증
- `dart_sim` (5 tests): Static PSM `More Data=1` 연속 `PS-Poll` 검증, Option B 입구 게이트·직후 ACK 필터링, DNS/SYN 즉시 CAM 진입, Student-t 양측 p-value 정확도, 8개 정책 동일 작업량·세션 비겹침·`0 µs` 시간 보존 검사

### 2.2 릴리스 빌드 및 전체 실험 실행 (CSV 7종 재생성)
```powershell
cargo build --release --workspace
.\target\release\dart_sim.exe
```
또는 Cargo로 직접 실행할 수 있습니다.
```powershell
cargo run --release -p dart_sim
```
- 실행 시 프로젝트 루트의 `results/` 폴더에 7개 CSV 파일을 자동 생성하며, 모든 시드(20 seeds × 전체 실험)에서 작업량 일치 및 시간 보존 Sanity Check를 통과합니다.

### 2.3 논문용 300 DPI 그래프 5종 재생성
```powershell
py -3.13 scripts/plot.py
```
- `results/*.csv`를 읽어 `figures/` 폴더에 5개 그림의 300 DPI PNG와 벡터 PDF를 생성합니다.

---

## 3. Google Anneal 정형 검증 재현 절차 (WSL2 Ubuntu-24.04)

`cargo-anneal`은 Linux 네이티브 격리 샌드박스(`bubblewrap`, ExecSeal Tier 1)와 공백 없는 Linux 경로를 필요로 합니다.

### 3.1 검증된 소스 무결성 즉시 대조 (Windows PowerShell)
이미 동기화된 `crates/dart_kernel/anneal/receipt.json`이 현재 워크스페이스의 `crates/dart_kernel/src/lib.rs`와 비트 단위로 일치하는지 아래 명령으로 즉시 확인할 수 있습니다.
```powershell
(Get-FileHash crates\dart_kernel\src\lib.rs -Algorithm SHA256).Hash.ToLower()
$r = Get-Content crates\dart_kernel\anneal\receipt.json -Raw | ConvertFrom-Json
"status: $($r.status) | taint: $($r.taint_reasons.Count) | lib.rs sha256: $($r.sources[0].sha256) | replayed: $($r.audit.replayedDeclarations)"
```
- 기대 해시: `27f4b47a14363388db4b941a565c88576ebc64ae3ca154bc767313d1e4e46290`
- 기대 상태: `status: crate_verified | taint: 0 | replayed: 4664`

### 3.2 WSL2 Ubuntu-24.04에서 전체 무오염 검증 재실행
1. WSL2 Ubuntu-24.04에 `cargo-anneal`(`v0.2.0-alpha.19`) 및 `bubblewrap` 설치 후 `cargo anneal setup` 완료.
2. 클론한 저장소 루트에서 공백 없는 Linux 네이티브 경로로 `crates/dart_kernel` 복사:
   ```bash
   mkdir -p ~/anneal-work/dart_kernel/proof
   cp -r ./crates/dart_kernel/src ~/anneal-work/dart_kernel/
   cp ./crates/dart_kernel/Cargo.toml ~/anneal-work/dart_kernel/
   cp -r ./crates/dart_kernel/anneal/* ~/anneal-work/dart_kernel/proof/
   ```
3. 전체 크레이트 무오염 검증 실행 (`--fast-check`, `--allow-*` 미사용):
   ```bash
   cargo anneal verify \
     --request ~/anneal-work/dart_kernel/proof/request.json \
     --receipt-out ~/anneal-work/dart_kernel/proof/receipt.json \
     --artifacts ~/anneal-work/art_verify \
     --verbose --format human
   ```
4. 기대 판정:
   ```text
   [OK] CRATE VERIFIED (36/36 required crate bodies)  [STAGE 0 ALPHA -- EXPERIMENTAL]
     Containment: linux_bwrap (ExecSeal Tier 1)
     Axioms     : [Classical.choice, Quot.sound, propext] (4664 replayed kernel declarations, 0 sorry)
   ```

---

## 4. 핵심 실험 성과 요약 (20-Seed Mean, Saha 2015 / Halperin 2010)

| 비교 기준 | 평균 전력 | 유휴 청취 에너지 | Null Frame | 평균 PLT | $\text{EDP}_{\text{E2E}}$ | $\text{EDP}_{\text{PLT}}$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| vs. A-PSM 100 ms (Saha) | **-15.7%** | **-39.8%** | **-50.6%** | +2.1% (+7.2 ms) | **-12.3%** | **-13.9%** |
| vs. A-PSM 200 ms (Saha) | **-27.6%** | **-57.1%** | **-48.9%** | +2.2% (+7.3 ms) | **-24.4%** | **-26.0%** |
| vs. A-PSM 100 ms (Halperin) | **-8.8%** | **-39.8%** | **-50.6%** | +2.1% (+7.2 ms) | **-5.1%** | **-6.8%** |
| vs. A-PSM 200 ms (Halperin) | **-16.4%** | **-57.1%** | **-48.9%** | +2.1% (+7.2 ms) | **-12.7%** | **-14.5%** |
| vs. Static PSM (Saha) | +21.4% | +198.5% | — | **-42.4%** (-253.5 ms) | **-36.9%** | **-30.1%** |
