module
public import Resonant.Directional.Supremum
public import Resonant.LogBounds.Restriction

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι J : Type} {R : Regime ι} {I : ι → Set ℝ} {n k : ℕ}
  {N : ℕ} {B : Base N} {F : Family N} {V : ℝ → X B} {t : ℝ}


/-- Away from the time window a continuous slice suffices for this restriction.
In particular the germs at its two ends do not use an extension hypothesis. -/
def restrict (B : Base N) (φ : Field N) : X B :=
  if h : ContinuousOn φ B.d.closed then res B h else 0

lemma restrict_real {φ : Field N} (h : ContinuousOn φ B.d.closed) :
    Realizes B φ (restrict B φ) := by
  unfold restrict
  rw [dite_eq_left h]
  exact fun _ => rfl

def JointAt (B : Base N) (F : Family N) (t : ℝ) :=
  ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)

def sectionAt (B : Base N) (F : Family N) := fun t => restrict B (F t)

lemma JointAt.represent (h : JointAt B F t) :
    ∀ᶠ u in 𝓝 t, ∀ y : B.d.closed, F u y = sectionAt B F u y := by
  have hs : ∀ᶠ u in 𝓝 t, ∀ y ∈ B.d.closed, ContinuousAt (Function.uncurry F) (u,y) :=
    tube_event B t (P := fun a y => ContinuousAt (Function.uncurry F) (a,y)) fun y hy =>
      (((h _ hy).of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by simp)).mono
        fun _ hu => hu.continuousAt
  filter_upwards [hs] with u hu
  exact restrict_real (φ := F u) fun y hy =>
    ((hu y hy).comp (f := fun x => (u,x)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma finite_time (hk : ∀ᶠ u in 𝓝 t, ∀ y ∈ B.d.closed,
    ContDiffAt ℝ (↑(k+1):ℕ∞ω) (Function.uncurry F) (u,y))
    (he : ∀ᶠ u in 𝓝 t, ∀ y : B.d.closed, F u y = V u y) :
    ContDiffAt ℝ (k:ℕ∞ω) V t := by
  induction k generalizing F V
  all_goals
    have hs : ∀ᶠ u in 𝓝 t, HasDerivAt V (deriv V u) u ∧
        ∀ y : B.d.closed, changeH F u y = deriv V u y := by
      filter_upwards [hk,eventually_eventually_nhds.mpr he] with u hu hh
      obtain ⟨p,hp,hw⟩ := strict_restrict (F := F) (V := V) (h := u)
        (fun y hy => (hu y hy).of_le (by simp)) hh
      rw [hp.hasDerivAt.deriv]
      exact ⟨hp.hasDerivAt,hw⟩
  case zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,hs,fun _ hh => hh.1.continuousAt.continuousWithinAt⟩
  case succ k ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun u => (1 : ℝ →L[ℝ] ℝ).smulRight (deriv V u),
      ⟨_,hs,fun _ hh => hh.1.hasFDerivAt⟩,contDiffAt_const.smulRight
        (ih (F := changeH F) ?_ (hs.mono fun _ hu => hu.2))⟩
    filter_upwards [hk] with u hu y hy
    exact ((hu y hy).fderiv_right (m := ↑(k+1)) (by simp)).clm_apply contDiffAt_const

lemma JointAt.smooth (h : JointAt B F t) : ContDiffAt ℝ ∞ (sectionAt B F) t := by
  apply contDiffAt_infty.mpr
  intro k
  apply finite_time _ h.represent
  apply tube_event B t
  exact fun y hy => ((h y hy).of_le (show (↑(k+1):ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)

lemma JointAt.eval (h : JointAt B F t) (k : ℕ) (x : B.d.closed) :
    iteratedFDeriv ℝ k (Function.uncurry F) (t,x.val) (fun _ => (1,0)) =
      iteratedDeriv k (sectionAt B F) t x := by
  have he : (fun u => F u x) =ᶠ[𝓝 t] (fun u => sectionAt B F u x) :=
    h.represent.mono fun _ hh => hh x
  have hd := along (F := Function.uncurry F) (γ := fun u => (u,x.val)) (t := t)
    (fun u => (hasDerivAt_id' u).prodMk (hasDerivAt_const _ _))
    ((h x x.2).of_le (show (k:ℕ∞ω) ≤ ∞ by simp))
  exact hd.symm.trans ((he.iteratedDeriv_eq _).trans
    (LogBounds.post_linear (ContinuousMap.evalCLM ℝ x) h.smooth k))

end Corner.Directional
