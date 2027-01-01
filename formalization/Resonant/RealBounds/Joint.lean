module
public import Resonant.RealBounds.Panel

@[expose] public noncomputable section
namespace Corner.RealBounds
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed Turning
variable {ι : Type} {R : Regime ι} {σ x : ι → ℝ} {I : ι → ℕ} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T L A₀ β q : ℝ} {F : ι → Family N} {W : ι → FieldsW N}
  {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {ξ : ι → E N}


variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {u : ι → Y} {f : ι → Y → Z}

omit [NormedSpace ℝ Y] in
lemma finish (hu : Cost R false u) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in R.l, ‖u i‖ ≤ C * (R.h i)^(-C) := by
  obtain ⟨A,ha,he⟩ := Variation.Growth.finish hu R.scale
  filter_upwards [eventually_ge_atTop A] with C hc
  filter_upwards [he,R.scale] with i hi hs
  exact hi.trans (mul_le_mul hc (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2
    (neg_le_neg hc)) (Real.rpow_nonneg hs.1.le _) (ha.le.trans hc))

lemma limit (h : Mixed.Path R u false n f) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in R.l,
      ‖iteratedFDeriv ℝ n (f i) (u i)‖ ≤ C * (R.h i)^(-C) := finish (h.iterated _ le_rfl)

lemma constant {S : Set Y} {g : Y → Z} {A : ℝ}
    (h : ∀ y ∈ S, ‖iteratedFDeriv ℝ n g y‖ ≤ A) : FirstJet S (fun _ => g) n A := by
  refine ⟨fun _ => 0,⟨fun _ _ => hasDerivAt_const ..,fun ε he => ?_⟩,
    fun _ hy => ⟨h _ hy,by rw [norm_zero]; exact (norm_nonneg _).trans (h _ hy)⟩⟩
  exact Eventually.of_forall fun a _ _ => by simpa using mul_nonneg he.le (abs_nonneg a)

abbrev panels (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ)
    (K T p : ℝ) (F : ι → Family N) (W : ι → FieldsW N) :=
  ∀ᶠ i in R.l, Panel B U (I i) (R.h i) K T p (F i) (W i)

lemma joint_time (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hf : FrameBounds B U R σ I L A₀) (hp : panels B U R I K T p F W)
    (hs : ∀ᶠ i in R.l, σ i ∈ timeBox (R.h i) p ∧ ξ i ∈ B.d.closed) (n : ℕ) :
    Mixed.Path R (fun i => (σ i,ξ i)) false n (fun i => coeff B U (R.h i)) ∧
    Mixed.Path R (fun i => (σ i,ξ i)) false n (fun i => errorField B U (R.h i)) ∧
    Mixed.Path R (fun i => (σ i,ξ i)) false n (fun i => Function.uncurry (F i)) := by
  have hs' := (R.pos.and hs).mono fun i hi => And.intro (box_unique hi.1 p) hi.2
  exact ⟨(coeff_jets hv hl hu hf.time n n).joint le_rfl hs'
      (hp.mono fun _ hi => hi.coeff_rep),
    (flat_error hf.reg hf.flat hf.time n n).lower.joint le_rfl hs'
      (hp.mono fun _ hi => hi.error_rep),
    (hf.vec n n).joint le_rfl hs' ((hp.and R.pos).mono fun _ hi => hi.1.mode_rep hi.2)⟩

lemma joint_correct (s : Sample B U R σ x I L A₀ K T p)
    (hp : panels B U R I K T p F W) (hs : ∀ᶠ i in R.l, ξ i ∈ B.d.closed) (n : ℕ) :
    Mixed.Path R (fun i => ((σ i,x i),ξ i)) false n
      (fun i => correct (F i) (W i) (R.h i)) := by
  have h := s.correction (F := F) (W := W) (hp.mono fun _ hi => hi.graph) n n
  exact h.joint le_rfl ((s.on_box.and hs).mono fun _ hi => ⟨hi.1.1,hi.1.2,hi.2⟩)
    (hp.mono fun _ hi => hi.correction_rep)

end Corner.RealBounds
