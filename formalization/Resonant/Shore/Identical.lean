module
public import Resonant.Shore.Switch

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside
variable {T : Collar d} {L : ∀ i, Collar (B i)} {u : ℕ → ℝ}


/-- Agreement of every jet at the specified point, expressed via constant sequences. -/
def Identical {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (x : X) (F G : X → Z) :=
  ∀ k, Tracks atTop (fun _ : ℕ => x) x k (fun _ => F) G

lemma identical (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x)
    (he : JetEq {x} p q) : Identical x p q := by
  refine fun _ => ⟨hq,.of_forall fun _ => hp,fun j _ => ?_⟩
  rw [← he x rfl j]
  exact tendsto_const_nhds

namespace Identical
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {F G : X → Y} {A B : X → Z} {H J : Y → Z}

lemma value (h : Identical x F G) : F x = G x :=
  tendsto_nhds_unique tendsto_const_nhds (h 0).value

lemma order (h : Identical x F G) (k : ℕ) :
    iteratedFDeriv ℝ k F x = iteratedFDeriv ℝ k G x :=
  tendsto_nhds_unique tendsto_const_nhds ((h k).atOrder k le_rfl)

lemma refl (hs : ContDiffAt ℝ ∞ F x) : Identical x F F :=
  fun k => Tracks.fixed hs tendsto_const_nhds k (.of_forall fun _ => hs)

lemma diff (h : Identical x F G) : Identical x (fderiv ℝ F) (fderiv ℝ G) :=
  fun k => (h (k+1)).diff

lemma pair (h : Identical x F G) (h' : Identical x A B) :
    Identical x (fun z => (F z,A z)) (fun z => (G z,B z)) :=
  fun k => (h k).pair (h' k)

lemma comp (h' : Identical (G x) H J) (h : Identical x F G) :
    Identical x (H ∘ F) (J ∘ G) := by
  intro k
  apply Tracks.comp _ (h k)
  rw [h.value]
  exact h' k

lemma post (h : Identical x F G) (hs : ContDiffAt ℝ ∞ H (G x)) :
    Identical x (H ∘ F) (H ∘ G) := (refl hs).comp h

end Identical

structure Twin (d e : Data N) (y : E N) : Prop where
  left : Geometry d
  right : Geometry e
  fst : y ∈ d.surface
  snd : y ∈ e.surface
  gap : JetEq {y} d.q e.q
  mean : JetEq {y} (Lap d.p) (Lap e.p)

namespace Twin
variable (h : Twin d e y) (T : Collar d) (U : Collar e)
include h

lemma gap_jets : Identical y d.q e.q := identical (h.left.gap_smooth _ h.fst.1)
  (h.right.gap_smooth _ h.snd.1) h.gap

lemma normal : Identical y d.normal e.normal := by
  let G (z : E N) := ‖z‖⁻¹ • z
  have hz : 0 < ‖gradient e.q y‖ := h.right.positive _ h.snd
  have hg : ContDiffAt ℝ ∞ G (gradient e.q y) :=
    ((contDiffAt_id.norm ℝ (norm_pos_iff.mp hz)).inv hz.ne').smul contDiffAt_id
  have hm : Identical y (gradient d.q) (gradient e.q) :=
    h.gap_jets.diff.post (InnerProductSpace.toDual ℝ (E N)).symm.contDiff.contDiffAt
  exact hm.post hg

lemma coords : Identical y (chart T) (chart U) := by
  have hl : y ∈ region T := (T.near h.left h.fst).self_of_nhds
  have hr : y ∈ region U := (U.near h.right h.snd).self_of_nhds
  have hp : Tendsto (fun _ : ℕ => T.π y) atTop (𝓝 (U.π y)) := by
    rw [(T.base h.left h.fst).2,(U.base h.right h.snd).2]
    exact tendsto_const_nhds
  have ht : Tendsto (fun _ : ℕ => T.ρ y) atTop (𝓝 (U.ρ y)) := by
    rw [(T.base h.left h.fst).1,(U.base h.right h.snd).1]
    exact tendsto_const_nhds
  intro k
  have a : Tracks atTop (fun _ : ℕ => T.π y) (U.π y) (k+1) (fun _ => d.q) e.q := by
    rw [(T.base h.left h.fst).2,(U.base h.right h.snd).2]
    exact h.gap_jets _
  exact implicit_tracks (hp.prodMk_nhds ht.neg)
    (.of_forall fun _ => chart_smooth hl) (chart_smooth hr)
    (.of_forall fun _ => chart_eq hl) (chart_eq hr) (chart_inv h.right hr)
    (frame_tracks hp ht.neg a (gap_nz h.right (foot_mem hr)))

lemma point : Identical y T.π U.π := (h.coords T U).post contDiffAt_fst

lemma signed : Identical y T.ρ U.ρ := by
  have ht := (h.coords T U).post (H := fun z : E N × ℝ => -z.2) contDiffAt_snd.neg
  simpa only [Function.comp_def,chart,neg_neg] using ht

end Twin


end Corner.Shore
