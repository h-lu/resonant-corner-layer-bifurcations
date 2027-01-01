module
public import Resonant.Branches.Sheet

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

def readout (B : Base N) (U : Family N) (j : ℕ) (h K : ℝ) (F : Family N) (z : ℝ × ℝ) :=
  coord B U j h (h^K) z.1 ((z.2-offsetAt B F U h z.1)/timeH h z.1)

lemma pairing_of_same {f g φ : Field N} (he : Same B.d f g) :
    Pairing B.d φ f = Pairing B.d φ g := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem B.ok.isOpen.measurableSet] with z hz
  rw [he (subset_closure hz)]

namespace Local
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma read (ht : |t| < h^q) (hy : |y| ≤ h^β) :
    let χ := localChart B U j h K F W
    let z := (t,Pairing B.d (F t) (χ.u t y))
    ContDiffAt ℝ ∞ (readout B U j h K F) z ∧ readout B U j h K F z = y := by
  have hp := s.inside ht.le hy
  let x := inverseY B U j h (h^K) t y
  change ContDiffAt ℝ ∞ _ (t,Pairing B.d (F t) (physicalGraph U h W (t,x))) ∧
    readout _ _ _ _ _ _ (t,Pairing B.d (F t) (physicalGraph U h W (t,x))) = y
  have hx : |x| ≤ h^T := hp.1.le
  rw [offset_eq (s.data.graph ht.le hx)]
  have hh := (s.zero_graph ht.le).sec.reg.pos.ne'
  let z := (t,offsetAt B F U h t + timeH h t * x)
  have he : (z.2 - offsetAt B F U h z.1) / timeH h z.1 = x := by
    dsimp [z]
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hh]
  constructor
  · have hc := (s.data.reg t ht.le).coord (s.data.tests t ht.le) hx
    rw [← he] at hc
    exact hc.comp (f := fun a : ℝ × ℝ => (a.1,(a.2-offsetAt B F U h a.1)/timeH h a.1)) z
      (contDiffAt_fst.prodMk ((contDiffAt_snd.sub
        ((s.offset_smooth ht).comp z contDiffAt_fst)).div
          ((time_smooth h).contDiffAt.comp z contDiffAt_fst) hh))
  · change coord _ _ _ _ _ _ ((z.2-offsetAt B F U h z.1)/timeH h z.1) = _
    rw [he]
    exact hp.2.1

lemma unique (ht : |t| < h^q) (hx : |x| ≤ h^β) (hy : |y| ≤ h^β)
    (he : Same B.d ((localChart B U j h K F W).u t x) ((localChart B U j h K F W).u t y)) :
    y = x := by
  rw [← (s.read ht hy).2,← pairing_of_same (B := B) he]
  exact (s.read ht hx).2

lemma embeds : let χ := localChart B U j h K F W
    Embeds B.d (rootSet χ.m (h^p)) χ.u := by
  let A := {z : ℝ × ℝ | |z.1| < h^q ∧ |z.2| < h^β}
  have ha : IsOpen A := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  refine ⟨A,ha,fun z hz => ?_,F,readout B U j h K F,?_⟩
  · exact ⟨hz.1.trans_lt s.room,s.data.root_inside (hz.1.trans s.room.le) hz.2⟩
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  exact ⟨fun z hz => ⟨s.lift_smooth ht.le hy.le z hz,(s.zero_graph ht.le).joint z hz⟩,
    s.read ht hy.le,fun _ hh he => s.unique ht hy.le hh.2.le he⟩

lemma crossing (hb : Peak (localChart B U j h K F W).m (h^p) b)
    (hf : (localChart B U j h K F W).m b = 0) :
    let χ := localChart B U j h K F W
    OneCrossing B.d (h^p) χ.m χ.u :=
  one_crossing (B := B) s.shape.toArc hb hf s.embeds

end Local

end Corner.Turning
