module
public import Resonant.InverseSquare.Slope

@[expose] public noncomputable section
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}


abbrev Family := ℕ → ℕ → Bool → Line

structure Roots (v : Normal) (K : Set ℝ) (U : ℝ → Levels) (H : Family)
    (j : ℕ) (C : ℝ) : Prop where
  pos : 0 < C
  data : ∀ n m, j ≤ n+m → ∀ σ, ∀ ρ ∈ K,
    0 < H n m σ ρ ∧ U ρ (H n m σ ρ) n m σ = 0 ∧
    H n m σ ρ * normFreq ρ n m / Real.sqrt v.a ≤ 2
  lip : ∀ n m, j ≤ n+m → ∀ σ, LocallyLipschitzOn K (inverse (H n m σ))
  speed : ∀ n m, j ≤ n+m → ∀ σ, ∀ᵐ ρ ∂volume.restrict K,
    DifferentiableAt ℝ (inverse (H n m σ)) ρ ∧
    |deriv (inverse (H n m σ)) ρ - 2*ρ*(n:ℝ)^2/v.a| ≤ 2*C/ρ

lemma roots (ha : 0 < v.a) (hp : K ⊆ Ioi 0) (hk : MeasurableSet K)
    (hs : ShapeCenters v K U) : ∃ H j C, Roots v K U H j C := by
  obtain ⟨ε,_,C,hC,hh⟩ := hs
  obtain ⟨j,hj⟩ := hh 1 zero_lt_one
  choose! H hH using fun n m hn σ => (hj n m hn).1 σ
  refine ⟨H,j,C,hC,?_,?_,?_⟩
  · intro n m hn σ ρ hρ
    obtain ⟨hh,he,hb,_⟩ := (hH n m hn σ).2.1 ρ hρ
    refine ⟨hh.1,he,?_⟩
    unfold normFreq
    linarith [(abs_le.mp hb).2]
  · intro n m hn σ
    exact inverse_lip (hH n m hn σ).1 fun ρ hρ => ((hH n m hn σ).2.1 ρ hρ).1.1
  intro n m hn σ
  filter_upwards [ae_restrict_mem hk,(hH n m hn σ).2.2] with ρ hρ he
  exact inverse_speed ha (hp hρ) ((hH n m hn σ).2.1 ρ hρ).1.1 he.1 he.2


end Corner.InverseSquare
