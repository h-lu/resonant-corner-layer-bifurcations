module
public import Resonant.Crossing.Ordered

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}

def RepresentsFamily (B : Base N) (h : ℝ) (F : Family N) (V₀ : ℝ → X B) :=
  ∀ᶠ t in 𝓝 h, ∀ x : B.d.closed,
    ContDiffAt ℝ ∞ (Function.uncurry F) (t,x.val) ∧ F t x = V₀ t x

lemma RepresentsFamily.step (he : RepresentsFamily B h F V₀) :
    (∀ᶠ t in 𝓝 h, HasDerivAt V₀ (deriv V₀ t) t) ∧
      RepresentsFamily B h (changeH F) (deriv V₀) := by
  rw [RepresentsFamily] at he
  rw [RepresentsFamily,← eventually_and]
  filter_upwards [eventually_eventually_nhds.mpr he] with t ht
  obtain ⟨p,hp,hv⟩ := strict_restrict (V := V₀) (F := F) (h := t)
    (fun x hx => (ht.self_of_nhds ⟨x,hx⟩).1.of_le (by simp))
    (ht.mono fun _ hr x => (hr x).2)
  rw [hp.hasDerivAt.deriv]
  refine ⟨hp.hasDerivAt,fun x => ⟨?_,hv x⟩⟩
  exact ((ht.self_of_nhds x).1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma RepresentsFamily.smooth (he : RepresentsFamily B h F V₀) : ContDiffAt ℝ ∞ V₀ h := by
  apply contDiffAt_infty.mpr
  intro n
  induction n generalizing F V₀ with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,he.step.1,fun _ h' => HasDerivAt.continuousAt h' |>.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (deriv V₀ t),
      ⟨_,he.step.1,fun _ h' => HasDerivAt.hasFDerivAt h'⟩,?_⟩
    exact contDiffAt_const.smulRight (ih he.step.2)

lemma potential_rep (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε) :
    RepresentsFamily B h (scalarPot B.d U) (potential B U) := by
  filter_upwards [isOpen_Ioo.eventually_mem ht] with t hh x
  have he := hs _ hh
  have hu := he.smooth x x.2
  have hp := (B.ok.mean_smooth _ x.2).comp (f := Prod.snd) (t,x.val) contDiffAt_snd
  exact ⟨((contDiffAt_const.mul (hu.sub hp)).div contDiffAt_fst he.pos.ne').div
    (contDiffAt_fst.pow 2) (pow_ne_zero 2 he.pos.ne'),he.eval x⟩

lemma potential_smooth (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε) :
    ContDiffAt ℝ ∞ (potential B U) h := (potential_rep hs ht).smooth

end Corner.Isolate
