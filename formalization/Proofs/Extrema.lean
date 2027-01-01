module
public import Waves.Analysis

/-!
Adapted from OpenAI Math, lean/OAI/Analysis/AllenCahn/Basic.lean, lines 70–81,
revision 231fff3d84657fd4e36282e32c099d048bbe6b68. Apache License 2.0,
see licenses/OpenAI-Math-LICENSE. The one-variable lemma is unchanged.
The upper test and the two tests in product coordinates are new.
-/
public noncomputable section
open Set Filter Topology
namespace OAI.DeGiorgi
lemma second_deriv_nonneg_of_local_min {f : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousAt f x) (hm : IsLocalMin f x) : 0 ≤ deriv (deriv f) x := by
  by_contra h
  have hn : deriv (deriv f) x < 0 := lt_of_not_ge h
  have hmax := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hf
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hm, hmax] with y hy hz using le_antisymm hz hy
  have hz := he.deriv.deriv_eq
  have hz0 : deriv (deriv f) x = 0 := by
    calc deriv (deriv f) x = deriv (deriv (fun _ : ℝ => f x)) x := hz
         _ = 0 := by simp
  linarith
end OAI.DeGiorgi

namespace Tangential

lemma d2_nonpos {f : Line} {x : ℝ} (hf : ContinuousAt f x) (hm : IsLocalMax f x) :
    deriv (deriv f) x ≤ 0 := by
  have h := OAI.DeGiorgi.second_deriv_nonneg_of_local_min hf.neg hm.neg
  have ee : deriv (-f) = -(deriv f) := funext fun t => deriv.neg
  rw [ee, deriv.neg] at h
  exact neg_nonneg.mp h

lemma lap_nonneg {f : Field} {x : Pt} (hf : ContinuousAt f x) (hm : IsLocalMin f x) :
    0 ≤ lap f x := by
  have hx : ContinuousAt (fun t => (t,x.2)) x.1 := by fun_prop
  have hy : ContinuousAt (fun t => (x.1,t)) x.2 := by fun_prop
  exact add_nonneg
    (OAI.DeGiorgi.second_deriv_nonneg_of_local_min (hf.comp hx) (hx.eventually hm))
    (OAI.DeGiorgi.second_deriv_nonneg_of_local_min (hf.comp hy) (hy.eventually hm))

lemma lap_nonpos {f : Field} {x : Pt} (hf : ContinuousAt f x) (hm : IsLocalMax f x) :
    lap f x ≤ 0 := by
  have hx : ContinuousAt (fun t => (t,x.2)) x.1 := by fun_prop
  have hy : ContinuousAt (fun t => (x.1,t)) x.2 := by fun_prop
  exact add_nonpos (d2_nonpos (hf.comp hx) (hx.eventually hm)) (d2_nonpos (hf.comp hy) (hy.eventually hm))

end Tangential
