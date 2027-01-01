module
public import Resonant.Means.Jets
public import Resonant.Locality.Isolated
public import Resonant.Reference.Result
public import Resonant.Directional.Result

@[expose] public noncomputable section
namespace Corner.Means
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {p q u w f g φ ψ : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {H : ℕ → ℝ} {I : ℕ → ℕ}


lemma linked (hd : Geometry d) (hD : Label d D) (hr : r < d.r₀)
    (hp : p ∈ CollarMeans d D r) (hu : Reference v d D U)
    (hw : Reference v (d.mean p) D V) :
    Linked v d (d.mean p) D U V :=
  ⟨hd,mean_geometry hd hp.1,hD,hD,fun _ _ _ => rfl,(jets hd hD hr hp).2,hu,hw⟩

theorem transfer (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hu : Reference v d D U) (hi : Isolated d U H L A 2) (hr : r < d.r₀)
    (hp : p ∈ CollarMeans d D r) :
    JetEq d.surface p d.p ∧ ∃ V, Reference v (d.mean p) D V ∧
      Isolated (d.mean p) V H L A 1 ∧ Offset d (d.mean p) U V H L := by
  obtain ⟨W,hW⟩ := RefBuild.single_reference hv (mean_geometry hd hp.1) (D := D) hD
  exact ⟨(jets hd hD hr hp).1,W,hW,(linked hd hD hr hp hu hW).isolated hv hi⟩

def Diagrams (d e : Data N) (D : Set (E N)) (U : Family N) (H : ℕ → ℝ) (L C : ℝ)
    (M : ℕ) (s : ℝ) :=
  ∀ᶠ i in atTop, ∃ (m : Line) (u : ℝ → ℝ → Field N) (j : ℕ),
    Count d (H i) (U (H i)) (Iio (-((H i)^L))) j ∧
      Branches e D C M 0 (H i) (H i^s) j m u

lemma diagrams (ho : Offset d e U V H L) {χ : ℕ → ScalarChart N} {ε : ℕ → ℝ}
    (hs : ScalarSequence e D V H L A C M 0 t s χ ε) :
    Diagrams d e D U H L C M s := by
  filter_upwards [ho,hs.2.2.2.2.2.1] with i h₁ h₂
  obtain ⟨j,hj,hb⟩ := h₂.1
  exact ⟨_,_,j,h₁ j hj,hb⟩

theorem pointwise (hd : Geometry d) (hv : Calibrated v) (hD : Label d D) (hne : D.Nonempty)
    (hu : Reference v d D U) (hi : Isolated d U H L A 2) (hr : r < d.r₀)
    (hp : p ∈ CollarMeans d D r) :
    JetEq d.surface p d.p ∧ ∀ᶠ M : ℕ in atTop, ∀ᶠ C in atTop, ∀ᶠ s in atTop,
      Diagrams d (d.mean p) D U H L C M s := by
  obtain ⟨hj,W,hW,hm,hc⟩ := transfer hd hv hD hu hi hr hp
  obtain ⟨T,_,ht⟩ := singleMode v hv _ (mean_geometry hd hp.1) D hD hne W hW H L A hm
  refine ⟨hj,?_⟩
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop T)] with M hM hT
  have ho : Orders M 0 := ⟨hM,le_rfl,one_pos⟩
  filter_upwards [ht M 0 ho (by simpa only [m₀,zero_mul,sub_zero,one_mul] using hT)] with C hC
  filter_upwards [hC] with s hs
  obtain ⟨_,_,_,_,_,hs',_⟩ := hs
  exact diagrams hc hs'

end Corner.Means
