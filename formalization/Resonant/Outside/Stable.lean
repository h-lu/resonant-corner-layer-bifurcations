module
public import Corner.Actual
public import Resonant.Outside.Linear

/-! The stable upper solution is the unique semistable solution,
even among solutions outside every prescribed layer class. -/
public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {f g : Field N} {l : ℝ} {W : Family N}

lemma lin_sum (hu : Solves d h u) (hv : Solves d h v) (hx : x ∈ d.Ω) :
    Lin d h u (u-v) x = -Lin d h v (u-v) x := by
  have he := hu.2.2 x hx
  have hf := hv.2.2 x hx
  unfold Corner.F Lap at he hf
  unfold Lin Lap
  rw [(hu.2.1.1 _ (subset_closure hx)).laplacian_sub (hv.2.1.1 _ (subset_closure hx)),
    Pi.sub_apply]
  linarith

lemma form_opp (hu : Solves d h u) (hv : Solves d h v) (hz : Represents z (fieldJet (u-v))) :
    h*(atSolution hd hu).Q z z = -(h*(atSolution hd hv).Q z z) := by
  have hc := sub_classical hu.2.1 hv.2.1
  rw [linear_classical _ z hc hz,linear_classical _ z hc hz,← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
  rw [lin_sum hu hv hx,neg_mul]

namespace Upper
variable (s : Upper d h c C U)
include s

lemma stable (hd : Geometry d) : Stable d h U := by
  obtain ⟨A⟩ := expansion (atSolution hd s.solves)
  obtain ⟨e,he,hv⟩ := A.realize
  have ho : Ordered d h U 1 (A.val 0) := A.ordered he (A.ortho_fields hv) 0
  refine ⟨A.val 0,ho,?_⟩
  obtain ⟨w,hw⟩ := ho.1
  obtain ⟨z,_,hn,hz⟩ := mode_energy hd s.solves hw
  apply pos_of_mul_pos_right _ s.pos.le
  rw [← hz,s.form_apply]
  exact (s.op hd).energy.pos hn

lemma unique (hd : Geometry d) (hv : Solves d h v) (hs : Semistable d h v) : Same d v U := by
  have hc := sub_classical s.classical hv.2.1
  obtain ⟨z,hz⟩ := Physical.classical hd (f := U-v) (fun _ hx => (hc.1 _ hx).of_le (by decide))
  have he := form_opp s.solves hv hz
  rw [s.form_apply] at he
  have hn := neg_nonpos.mpr (mul_nonneg s.pos.le (semi_form hd hv hs z))
  have heq : z = 0 := by
    by_contra h
    exact ((s.op hd).energy.pos h).not_ge (he.trans_le hn)
  have hu := val hz
  rw [heq,map_zero] at hu
  apply eq_closed hd (classical_cont hv.2.1) (classical_cont s.classical)
  filter_upwards [hu,Lp.coeFn_zero ℝ 2 (volume.restrict d.Ω)] with x hx h0
  exact (sub_eq_zero.mp (hx.symm.trans h0)).symm

lemma full (hd : Geometry d) : Corner.Upper d h U := by
  refine ⟨s.solves,⟨by simp,?_⟩,s.stable hd,fun _ hv hs => s.unique hd hv hs⟩
  intro x hx
  exact sub_pos.mp ((mul_pos s.cp s.pos).trans_le (s.lower _ hx.1.1))

end Upper

lemma strong_upper (hd : Geometry d) : StrongUpper d := by
  obtain ⟨c,_,C,_,h⟩ := upper_exists hd
  filter_upwards [h] with h hh
  obtain ⟨u,hu⟩ := hh
  exact ⟨u,hu.full hd⟩

end Corner.Outside
