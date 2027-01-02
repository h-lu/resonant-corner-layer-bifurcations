module
public import Resonant.Centers.Sides

@[expose] public noncomputable section
namespace Corner.Centers
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}


/-- Choose the mean zero independently of the tolerance in its asymptotic law. -/
def center (L : Levels) (ε : ℝ) (n m : ℕ) :=
  if h : ∃ t, t ∈ Ioo 0 ε ∧ meanLevel L t n m = 0 then h.choose else 0

lemma chosen (h : Passage (fun t => meanLevel L t n m) a b ε) :
    center L ε n m ∈ Ioo 0 ε ∧ meanLevel L (center L ε n m) n m = 0 := by
  have he := h.unique.exists
  rw [center,dite_eq_left he]
  exact he.choose_spec

lemma Control.law (H : Control v M L ε r B) (ha : 0 < v.a) (hρ : 0 < M.ρ) :
    CentersLaw v M L := by
  refine ⟨ε,H.interval,center L ε,fun δ hδ => ?_⟩
  obtain ⟨η,hη,j,hj⟩ := H.locate ha hρ hδ
  refine ⟨j,fun n m hnm hm => ?_⟩
  obtain ⟨hx,hp⟩ := hj n m hnm hm
  have hs := (hp false).mid (hp true)
  have hu := chosen (L := L) (n := n) (m := m) hs
  exact ⟨fun s => (hp s).unique,
    fun s _ ht he => (hp s).relative hx rfl rfl hη ht he,fun _ =>
      ⟨hu.1,hs.relative hx rfl rfl hη hu.1 hu.2,hu.2,fun _ ht he =>
        hs.unique.unique ⟨ht,he⟩ hu⟩⟩

theorem law (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ) :
    CentersLaw v M L := by
  have ha := hv.2.2.2.2.1
  obtain ⟨ε,r,B,H⟩ := control ha hw
  exact H.law ha hm.1

theorem plane (hv : Calibrated v) {d : Data 2} {D : Set (E 2)}
    (hm : PlaneModel v d D M) (hw : Waves v M L ψ) (hq : OnePair v M L ψ) :
    ∃ Y L' ψ', PlaneModel v d D Y ∧ Waves v Y L' ψ' ∧ CentersLaw v Y L' ∧ OnePair v Y L' ψ' :=
  ⟨M,L,ψ,hm,hw,law hv hm.1 hw,hq⟩


end Corner.Centers
