module
public import Resonant.MeanZoom.Ratio

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c t : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}

variable (J : Sheet v d S D R)
include J
lemma Sheet.ratio_jets (H : Ratio l d a h r t) (hP : ∀ᶠ i in l, P i ∈ S) :
    BoundedJets l (ratioField a h r t P (seqR d D R P h)) := by
  have hS := H.parameter.eventually J.smooth
  have ht : Local l (ratioField a h r t P (seqR d D R P h)) := by
    apply H.toWindow.local_reg
    filter_upwards [hS,hP] with i hi hpi x hx
    exact ((hi _ hpi).2 x (subset_closure hx)).sub ((J.pool.1 _ hpi) _ (subset_closure hx))
  have hg := H.gap_jets
  have hj : BoundedJets l (fun i (_ : E N) => t i) := .const H.small_t
  have hL : Tendsto (fun i => t i^3*h i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (H.parameter.mono_right nhdsWithin_le_nhds)
    · filter_upwards [H.hp,H.size] with i hi hs using mul_nonneg (pow_nonneg hs.2.1.le _) hi.le
    filter_upwards [H.hp,H.size] with i hi hs
    exact mul_le_of_le_one_left hi.le (pow_le_one₀ hs.2.1.le hs.2.2)
  have hp := ((J.stream hP).small hL).sample_jets H.toWindow
  have hr := J.residual_jets H hP
  apply boot ht (J.scaled_bdd H hP)
  intro n ih
  have h1 := (ih.mul ih ht ht).sub ((hg.mul hg).2 n) (ht.mul ht) (hg.mul hg).1
  have h2 := (ht.mul ht).sub (hg.mul hg).1
  refine ((((hj.2 n).mul h1 hj.1 h2).sub (hp.2 n) (hj.1.mul h2) hp.1).sub
    (hr.2 n) ((hj.1.mul h2).sub hp.1) hr.1).congr ?_
  intro L
  filter_upwards [H.inside L,H.hp,H.size,hS,hP] with i hi hh hi' hs hp' x hx
  exact (scaled_lap (R := baseR d D R (P i)) (J.geom hp') hh hi'.1 (hs _ hp').1 (hi x hx)).symm

lemma Sheet.ref_jets (V : View l d a h y) (hP : ∀ᶠ i in l, P i ∈ S) :
    BoundedJets l (field a h P (seqR d D R P h)) := by
  simpa only [ratioField,field,one_div] using J.ratio_jets (V.ratio J.base) hP




end Corner.MeanZoom
