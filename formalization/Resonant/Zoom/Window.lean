module
public import Resonant.Zoom.Physical

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}



structure Window (l : Filter ι) (d : Data N) (a : ι → E N) (h : ι → ℝ) : Prop where
  geom : Geometry d
  small : Tendsto h l (𝓝[>] 0)
  inside : ∀ R : ℝ, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ R → a i + h i • x ∈ d.Ω

lemma View.window (V : View l d a h y) (hd : Geometry d) : Window l d a h :=
  ⟨hd,V.small,V.inside hd⟩

def Limited (l : Filter ι) (c : ι → ℝ) := ∃ C, ∀ᶠ i in l, |c i| ≤ C

lemma limited (h : Tendsto c l (𝓝 s)) : Limited l c :=
  ⟨|s|+1,(h.abs.eventually (Iio_mem_nhds (show |s| < |s|+1 by linarith))).mono
    fun _ hi => le_of_lt hi⟩

lemma Limited.mul (ha : Limited l c) (hb : Limited l r) : Limited l (fun i => c i*r i) := by
  obtain ⟨C,hC⟩ := ha
  obtain ⟨D,hD⟩ := hb
  refine ⟨C*D,?_⟩
  filter_upwards [hC,hD] with i hi hj
  rw [abs_mul]
  exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)

lemma Limited.bounded (ha : Limited l c) : ∃ C > 0, ∀ᶠ i in l, |c i| ≤ C := by
  obtain ⟨C,hC⟩ := ha
  exact ⟨|C|+1,by positivity,hC.mono fun _ hi => hi.trans (by linarith [le_abs_self C])⟩

namespace Window
variable (W : Window l d a h)
include W

lemma zero : Tendsto h l (𝓝 0) := W.small.mono_right nhdsWithin_le_nhds
lemma pos : ∀ᶠ i in l, 0 < h i := W.small.eventually (eventually_mem_nhdsWithin)

lemma local_reg (c : ι → ℝ) (hf : ∀ᶠ i in l, Smooth d.Ω (A i)) :
    Local l (sample a h c A) := by
  intro R
  filter_upwards [W.inside R,hf] with i hi hs x hx
  exact contDiffAt_const.mul ((hs _ (hi x hx)).comp (f := fun z => a i+h i • z) x
    (by fun_prop))

lemma fixed_bdd (hc : Limited l c) (hf : Smooth d.closed f) :
    Bdd l (sample a h c (fun _ => f)) := by
  obtain ⟨C,hc,hC⟩ := hc.bounded
  obtain ⟨D,hD⟩ := W.geom.compact.exists_bound_of_continuousOn
    (show ContinuousOn f d.closed from fun _ hx => (hf _ hx).continuousAt.continuousWithinAt)
  intro R
  refine ⟨C*(|D|+1),by positivity,?_⟩
  filter_upwards [W.inside R,hC] with i hi hc x hx
  rw [sample,zoom,abs_mul]
  refine mul_le_mul hc ?_ (abs_nonneg _) (by positivity)
  rw [← Real.norm_eq_abs]
  exact (hD _ (subset_closure (hi x hx))).trans (by linarith [le_abs_self D])

lemma fixed (hc : Limited l c) (hf : Smooth d.closed f) :
    BoundedJets l (sample a h c (fun _ => f)) := by
  refine ⟨W.local_reg _ (Eventually.of_forall fun _ x hx => hf x (subset_closure hx)),fun n => ?_⟩
  induction n generalizing c f with
  | zero => exact W.fixed_bdd hc hf
  | succ n ih =>
    refine ⟨W.fixed_bdd hc hf,fun v => ?_⟩
    rw [sample_diff]
    exact ih (hc.mul (limited W.zero)) (f := D f v) (fun _ hx => D_inf (hf _ hx) v)

lemma oscillation (hf : Smooth d.closed f) (hc : Limited l (fun i => c i*h i))
    (h0 : Limited l (fun i => c i*f (a i))) :
    BoundedJets l (sample a h c (fun _ => f)) := by
  let T := sample a h c (fun _ => f)
  have hs := W.local_reg c (A := fun _ => f) (Eventually.of_forall fun _ x hx => hf x (subset_closure hx))
  have hb : Bdd l T := by
    obtain ⟨C,hc',hC⟩ := hc.bounded
    obtain ⟨D,hd,hD⟩ := h0.bounded
    obtain ⟨K,hK⟩ := W.geom.compact.exists_bound_of_continuousOn
      (show ContinuousOn (fderiv ℝ f) d.closed from fun _ hx =>
        ((hf _ hx).continuousAt_fderiv (by simp)).continuousWithinAt)
    intro R
    refine ⟨C*(|K|+1)*|R|+D,by positivity,?_⟩
    filter_upwards [W.inside |R|,hD,hC,hs |R|] with i hi ha hc ht x hx
    have he : ‖T i x - T i 0‖ ≤ C*(|K|+1)*‖x-0‖ := by
      apply (convex_closedBall (0:E N) |R|).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z hz => (ht _ (mem_closedBall_zero_iff.mp hz)).differentiableAt (by simp)) _
        (mem_closedBall_self (abs_nonneg R)) (mem_closedBall_zero_iff.mpr (hx.trans (le_abs_self R)))
      intro z hz
      have he := hK _ (subset_closure (hi z (mem_closedBall_zero_iff.mp hz)))
      unfold sample
      rw [fd_mul,fd_zoom,smul_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hc (he.trans (by linarith [le_abs_self K])) (norm_nonneg _) hc'.le
    rw [sub_zero,Real.norm_eq_abs] at he
    have hT : T i 0 = c i*f (a i) := by simp [T,sample,zoom]
    have he' := he.trans (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self R)) (by positivity))
    exact (abs_le.mpr (by rw [hT] at he'; constructor <;> linarith [abs_le.mp he',abs_le.mp ha]))
  refine ⟨hs,fun n => ?_⟩
  cases n with
  | zero => exact hb
  | succ n =>
    refine ⟨hb,fun v => ?_⟩
    rw [sample_diff]
    exact (W.fixed hc (f := D f v) (fun _ hx => D_inf (hf _ hx) v)).2 n

end Window

end Corner.Zoom

