module
public import Resonant.NormalODE.Perp
public import Resonant.NormalODE.Square

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


open Tangential.LineForm Energy
variable {W : Weight} {δ b : ℝ} {v : Normal}

def RegularShift (V : Line) (b : ℝ) := ¬ ∃ w, LineMode V (-b) w

lemma shift_of_inv (hV : Matched V) (hs : Shift V W δ)
    (hi : (form W (δ-b) 0).IsInvertible) : RegularShift V b := by
  rintro ⟨w,hw⟩
  have hm := (undilated hV).1 _ _ hw
  obtain ⟨P,hP⟩ := represent hs hm.1
  obtain ⟨hn,he⟩ := (Energy.weak_iff hP hs _).mp hm
  rw [show -b + δ = δ - b by ring] at he
  have hz : form W (δ-b) 0 P = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [pairing,he,sub_self,inner_zero_left,zero_mul,add_zero]
  have h : P = 0 := by
    obtain ⟨T,hT⟩ := hi
    apply T.injective
    rw [map_zero]
    exact (DFunLike.congr_fun hT P).trans hz
  simp [h] at hn

lemma shift_open (hV : Matched V) : IsOpen {b : ℝ | RegularShift V b} := by
  obtain ⟨W,δ,hs⟩ := shift hV
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  have hc : Continuous (fun s : ℝ => δ-s) := by fun_prop
  exact (hc.continuousAt.eventually (iso_near (regular_inv (b := b) hs hb))).mono
    fun _ h => shift_of_inv hV hs h

lemma upper_regular (hv : Calibrated v) : RegularShift v.upper 0 := by
  obtain ⟨b,hb,_,h⟩ := hv.laws.2.2.2.2.2.1
  rintro ⟨w,hw⟩
  linarith [h _ _ hw]

lemma unshifted_unique (hV : Matched V) (hn : RegularShift V 0) {w : Line}
    (hs : ContDiff ℝ 2 u) (hu : PolynomialGrowth u) (he : ∀ s, A V u s = f s)
    (hs' : ContDiff ℝ 2 w) (hu' : PolynomialGrowth w) (he' : ∀ s, A V w s = f s) : u = w := by
  apply sub_eq_zero.mp
  refine poly_zero hV hn (hs.sub hs') ?_ (fun t => ?_)
  · rw [show u-w = u+(fun _ => (-1:ℝ))*w by ext; simp [sub_eq_add_neg]]
    exact hu.add ((PolynomialGrowth.const (-1)).mul hu')
  · rw [A_sub V hs hs',he,he',sub_self]

end Corner.NormalODE
