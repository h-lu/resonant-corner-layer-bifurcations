module
public import Resonant.MeanZoom.Rate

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
lemma Sheet.error_jets (H : Ratio l d a h r t) (hp : ∀ᶠ i in l, P i ∈ S)
    (hs : ∀ᶠ i in l, Solves (d.mean (P i)) (h i) (A i))
    (hc : ∀ᶠ i in l, c i ≠ 0) (hl : Limited l (fun i => t i / h i / c i))
    (he : SmallJets l d (fun i => c i*h i*t i^2) (resR d D R P h))
    (hb : Bdd l (sample a r c (diffR d D R P A h))) :
    BoundedJets l (sample a r c (diffR d D R P A h)) := by
  have hS := H.parameter.eventually J.smooth
  have ha : Local l (sample a r c (diffR d D R P A h)) := H.toWindow.local_reg _ (by
    filter_upwards [hs,hS,hp] with i hi hr hpi x hx
    exact (interior_smooth (J.geom hpi) hi x hx).sub ((hr _ hpi).2 x (subset_closure hx)))
  have hT : BoundedJets l (fun i (_ : E N) => t i) := .const H.small_t
  have hL : BoundedJets l (fun i (_ : E N) => t i / h i / c i) := .const hl
  have hJ := J.ratio_jets H hp
  have hW := hJ.add hJ
  have hr := he.sample_jets H.toWindow
  apply boot ha hb
  intro n ih
  have h1 := (hW.2 n).add ((hL.2 n).mul ih hL.1 ha) hW.1 (hL.1.mul ha)
  have h2 := hW.1.add (hL.1.mul ha)
  have h3 := (hT.2 n).mul h1 hT.1 h2
  have h4 := hT.1.mul h2
  refine ((h3.mul ih h4 ha).add (hr.2 n) (h4.mul ha) hr.1).congr ?_
  intro L
  filter_upwards [H.inside L,H.size,hs,hS,hc,hp] with i hi ht hu hv hc hpi x hx
  unfold delta
  rw [diff_lap (D := D) (R := R) (J.geom hpi) ht.1 hu (hv _ hpi).1 (hi x hx)]
  simp only [Pi.mul_apply,Pi.add_apply,ratioField,sample,diffR,zoom,Pi.sub_apply]
  rw [← mul_assoc (t i / h i / c i),div_mul_cancel₀ _ hc]
  ring




end Corner.MeanZoom
