module
public import Resonant.Recurrence.Root

@[expose] public noncomputable section
namespace Corner.Recurrence
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t R C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}


open Crossing RankOne Isolate
variable {G : Common.Stage B}

lemma recover (hg : Smooth B.d.closed g)
    (he : Transversality.equation (h^3) u (restricted B hg) = 0)
    (hs : Screen B D U M R h u (restricted B hg))
    (hv : ClassicalField B.d (V h)) (hr : Prepared B.d D U p V M R h)
    (hh : h ≤ 1) (hp : SupLE B.d (g-p) (h^M))
    (hf : SupLE B.d (residual (B.d.mean p) V h) (h^M)) (hw : Realizes B (V h) w) :
    ‖u-w‖ ≤ 3*h^M := by
  obtain ⟨f,h,hu⟩ := represent hg hr.pos he
  have h' := hr.pos
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [Real.norm_eq_abs,ContinuousMap.sub_apply,← hu x,← hw x]
  apply close (Means.mean_geometry B.ok hg) h hv hr hh hp hf _ _ _ x.2
  · intro y hy
    have hy' := hs.inner ⟨y,hy⟩
    rwa [ContinuousMap.sub_apply,← hu,restricted_apply] at hy'
  · intro y hy
    have hy' := hs.outer ⟨y,hy⟩
    rwa [ContinuousMap.sub_apply,← hu,restricted_apply] at hy'

def currentProfile (G : Common.Stage B) (h : ℝ) := (2/h) • (G.refValue h - G.mean)
def change (G : Common.Stage B) (h : ℝ) (z : X B) := h⁻¹ • (z-G.mean)

def recovered (σ : Bool) (G : Common.Stage B) (h : ℝ) (M : ℕ) (z : X B) :=
  ∃ w, ‖w‖ ≤ h⁻¹ * (3*h^M) ∧ Root σ (G.inverse h) (G.vec h) (G.error h)
    (currentProfile G h) (change G h z) (G.val h) w

lemma recover_root (hg : Smooth B.d.closed g)
    (he : Transversality.equation (h^3) u (restricted B hg) = 0)
    (hs : Screen B D U M R h u (restricted B hg))
    (hn : σ = true → ¬ (linear h u (restricted B hg)).IsInvertible)
    (hr : Prepared B.d D U G.p G.ref M R h)
    (hh : h ≤ 1) (hp : SupLE B.d (g-G.p) (h^M))
    (hf : SupLE B.d (residual G.base.d G.ref h) (h^M)) (hm : G.frame h a b) :
    recovered σ G h M (restricted B hg) := by
  have hw := LogBounds.ref_real hm.margin.reg
  have h₀ := necessary (B := G.base) hm (g := g) hg (u := u) he hn rfl hw rfl
  refine ⟨h⁻¹ • (u-G.refValue h),?_,h₀.state,h₀.scalar,h₀.kernel⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr.pos).le]
  exact mul_le_mul_of_nonneg_left
    (recover hg he hs hm.margin.reg.field hr hh hp hf hw) (inv_pos.mpr hr.pos).le

end Corner.Recurrence
