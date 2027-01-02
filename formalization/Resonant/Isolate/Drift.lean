module
public import Resonant.Isolate.Window

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {L a t : ℝ} {τ : ι → ℝ}
    {Y : Type} [NormedAddCommGroup Y] {u v : ι → Y} {b : Bool}

variable [NormedSpace ℝ Y] {f : ι → ℝ → Y}

lemma along {α : Type} [Nonempty α] {P Q : ι → α → Prop}
    (ha : ∀ᶠ i in R.l, ∃ a, P i a)
    (h : ∀ a : ι → α, (∀ᶠ i in R.l, P i (a i)) → ∀ᶠ i in R.l, Q i (a i)) :
    ∀ᶠ i in R.l, ∀ a, P i a → Q i a := by
  have choice (i : ι) : ∃ a, ((∃ a, P i a) → P i a) ∧
      (Q i a → ∀ b, P i b → Q i b) := by
    by_cases hbad : ∃ b, P i b ∧ ¬ Q i b
    · obtain ⟨b,hb,hc⟩ := hbad
      exact ⟨b,fun _ => hb,fun he => (hc he).elim⟩
    push Not at hbad
    by_cases he : ∃ a, P i a
    · exact ⟨he.choose,fun _ => he.choose_spec,fun _ => hbad⟩
    exact ⟨Classical.arbitrary _,fun hh => (he hh).elim,fun _ => hbad⟩
  choose a h₁ h₂ using choice
  exact (h a (ha.mono fun _ hi => h₁ _ hi)).mono fun _ hi => h₂ _ hi

lemma subtime {σ : ι → ℝ} (ht : Cost R true τ)
    (hs : ∀ᶠ i in R.l, |σ i| ≤ |τ i|) : Cost R true σ := Cost.of_le ht hs

lemma mean_drift (g : ℝ → Y)
    (hs : ∀ x : ℝ, |x| ≤ |t| → ContDiffAt ℝ ∞ g x) :
    ∃ x : ℝ, |x| ≤ |t| ∧ ‖g t - g 0‖ ≤ ‖deriv g x‖ * ‖t‖ := by
  have hb : ∀ x ∈ Icc (-|t|) |t|, ContDiffAt ℝ ∞ g x := fun _ h => hs _ (abs_le.mpr h)
  have h0 : (0:ℝ) ∈ Icc (-|t|) |t| := abs_le.mp (by simp)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩
    (show ContinuousOn (fun x => ‖deriv g x‖) (Icc (-|t|) |t|) from
      fun _ h => (((hb _ h).continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := (1:ℝ)))).norm.continuousWithinAt)
  refine ⟨x,abs_le.mpr hx,?_⟩
  simpa only [sub_zero] using (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_deriv_le
    (f := g) (C := ‖deriv g x‖) (fun _ h => (hb _ h).differentiableAt (by simp))
    (fun _ h => hm h) h0 (abs_le.mp le_rfl)

lemma flat_drift (ht : Cost R true τ)
    (hs : ∀ σ, Cost R true σ → ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (f i) (σ i))
    (hd : ∀ σ, Cost R true σ → Cost R false (fun i => deriv (f i) (σ i))) :
    Cost R true (fun i => f i (τ i) - f i 0) := by
  have he : ∀ᶠ i in R.l, ∀ x, |x| ≤ |τ i| → ContDiffAt ℝ ∞ (f i) x :=
    along (R := R) (Eventually.of_forall fun _ => ⟨_,le_rfl⟩)
      (fun σ h => hs σ (subtime ht h))
  have ha : ∀ᶠ i in R.l, ∃ x, |x| ≤ |τ i| ∧
      ‖f i (τ i) - f i 0‖ ≤ ‖deriv (f i) x‖ * ‖τ i‖ := he.mono fun i hi => mean_drift (f i) hi
  let σ := fun i => if hx : ∃ x, |x| ≤ |τ i| ∧
      ‖f i (τ i) - f i 0‖ ≤ ‖deriv (f i) x‖ * ‖τ i‖ then hx.choose else 0
  have hb : ∀ᶠ i in R.l, |σ i| ≤ |τ i| ∧
      ‖f i (τ i) - f i 0‖ ≤ ‖deriv (f i) (σ i)‖ * ‖τ i‖ := by
    filter_upwards [ha] with i hi
    rw [show σ i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  exact Cost.of_le (Rate.prod (hd σ (subtime ht (hb.mono fun _ h => h.1))) ht
    (Eventually.of_forall fun _ => norm_nonneg _)) (hb.mono fun _ h => h.2)

end Corner.Isolate
