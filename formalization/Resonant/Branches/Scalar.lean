module
public import Resonant.Branches.Rate

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}
variable {A θ m : ℝ} {M : ℕ} {φ : Field N}

variable {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N}

lemma coverage (hp : Prepared B U H J L A₀ c)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hr : Controlled B U hp.down J K) (hs : Scaled B U hp.down J (4*K))
    (hm : 4*K < m) (hT : T < m) (ho : Orders M θ) (h₁ : m+1 < m₀ M θ) :
    ∀ᶠ A in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (H i)^p →
      Covers B D U (J i) A M θ (H i) K T m t := by
  filter_upwards [Zoom.converse_single B.ok hv hl hu ho] with A ha
  apply (short_iff
    (P := fun i => Covers B D U (J i.1) A M θ (H i.1) K T m i.2)).mp
  have ht := time_down hp.scope.time
  filter_upwards [capture_rate hs hm hT,root_rate hr hs (m₀ M θ),move_compare hp.down m,
      ht.eventually ha,ht.eventually (class_small B.ok hv hl hu ho A h₁)]
    with i hc hsmall he hret hcap
  refine ⟨hc,hsmall,fun f hf x hx => (hcap f hf _ hx).trans_le ?_,hret⟩
  exact (div_le_self (Real.rpow_nonneg (mul_pos (hp.down.1 _) (Real.exp_pos _)).le _)
    (by norm_num : (1:ℝ) ≤ 4)).trans he.2

lemma FamilyBounds.exact (s : FamilyBounds B U H J L A₀ c K T q β p Φ Ψ)
    (he : ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (H i)^p →
      Covers B D U (J i) A M θ (H i) K T m t) :
    ScalarSequence B.d D U H L A₀ A M θ T p (charts B U H J K Φ Ψ) H :=
  s.scalar ((s.strips.and he).mono fun _ hi _ ht => hi.1.slice ht (hi.2 _ ht))

lemma FamilyBounds.spectrum (s : FamilyBounds B U H J L A₀ c K T q β p Φ Ψ) :
    ∀ᶠ i in atTop, GraphSpectrum B.d U (H i) L T p β (charts B U H J K Φ Ψ i)
      (RankOne.continuation B U (J i) (H i) (H i^K)) :=
  s.strips.mono fun _ hi => hi.spectrum

theorem scalar_sequences (hp : Prepared B U H J L A₀ c)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ β : ℝ in atTop,
      ∃ m > T, ∀ M θ, Orders M θ → m+1 < m₀ M θ →
        ∀ᶠ A in atTop, ∀ᶠ p : ℝ in atTop,
          ∃ q Φ Ψ, FamilyBounds B U H J L A₀ c K T q β p Φ Ψ ∧
            ScalarSequence B.d D U H L A₀ A M θ T p (charts B U H J K Φ Ψ) H := by
  filter_upwards [families hp hv hl hu] with K hK
  filter_upwards [hK.2.2] with T hT
  filter_upwards [hT] with β hβ
  obtain ⟨m,hm⟩ := exists_gt (max T (4*K))
  have ht := (max_lt_iff.mp hm).1
  refine ⟨m,ht,fun M θ ho h₁ => ?_⟩
  filter_upwards [coverage hp hv hl hu hK.1 hK.2.1 (max_lt_iff.mp hm).2 ht ho h₁] with A ha
  filter_upwards [ha,hβ] with p hc hh
  obtain ⟨q,Φ,Ψ,s⟩ := hh
  exact ⟨q,Φ,Ψ,s,s.exact hc⟩

end Corner.Turning
