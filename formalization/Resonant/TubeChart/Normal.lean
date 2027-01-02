module
public import Resonant.TubeChart.Sweep

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


variable {δ₃ : Data 3}

namespace Revolved
variable (H : Revolved f ρ M)
include H

lemma foot (g : Placement) (x φ) : sweep M g (0,x,φ) = Placed M g x φ := by
  simp [sweep,line,H.place]

lemma frame_zero (g : Placement) (x φ) :
    OrthogonalTube.Regular M (sweep M g) (0,x,φ) :=
  sweep_regular H g (p := (0,x,φ)) (by simpa [Strip.Frame.zero_b] using H.pos x)
    (by simp [H.zero_c])

lemma realized {Q L : Field 3} (hr : Realizes f ρ g Q L) (x φ) :
    deriv (fun r => Q (sweep M g (r,x,φ))) 0 = 1/(M.a x)^3 := by
  obtain ⟨t,hγ,hn,hq⟩ := H.source x
  have he : (fun r => Q (sweep M g (r,x,φ))) = fun r => Q (g (revPoint f ρ t φ r)) := by
    funext r
    simp [sweep,spin_apply,line,hγ,hn,revPoint]
  rw [he,← hq]
  simpa using (hr 1 t φ).1

lemma gradient_eq (hd : Geometry δ₃) (hs : image (Placed M g) ⊆ δ₃.surface)
    (hr : Realizes f ρ g δ₃.q (Lap δ₃.p)) (x φ) :
    gradient δ₃.q (Placed M g x φ) =
      (1/(M.a x)^3) • D R (sweep M g) (0,x,φ) := by
  have hm (t θ) : sweep M g (0,t,θ) ∈ δ₃.surface := by
    rw [H.foot]; exact hs ⟨(t,θ),rfl⟩
  have h := (sweep_smooth H.toProfile g).differentiable (by simp) (0,x,φ)
  have hv := ((hd.gap_smooth _ (hm x φ).1).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (OrthogonalTube.rad h)
  have hx : ⟪gradient δ₃.q (sweep M g (0,x,φ)), D R (sweep M g) (0,x,φ)⟫ = 1/(M.a x)^3 :=
    (inner_gradient_left ..).trans (hv.deriv.symm.trans (H.realized hr x φ))
  have ht := surface_inner hd (OrthogonalTube.tan h) (fun s => hm s φ)
  have hp := surface_inner hd (ang h) (fun s => hm x s)
  rw [← H.foot]
  have he := (H.frame_zero g x φ).resolve (gradient δ₃.q (sweep M g (0,x,φ)))
  rw [real_inner_comm] at hx ht hp
  simpa only [hx,ht,hp,zero_div,zero_smul,add_zero] using he.symm

lemma geometry (hd : Geometry δ₃) (hs : image (Placed M g) ⊆ δ₃.surface)
    (hr : Realizes f ρ g δ₃.q (Lap δ₃.p)) (x φ) :
    δ₃.κ (Placed M g x φ) = 1/(M.a x)^3 ∧
    δ₃.normal (Placed M g x φ) = g.linearIsometryEquiv (spin φ (M.n x)) := by
  have hdq := H.gradient_eq hd hs hr x φ
  rw [sweep_R H.toProfile] at hdq
  have hpos : 0 < 1/(M.a x)^3 := by have := H.pos x; positivity
  have hu : ‖spin φ (M.n x)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,spin_inner,real_inner_self_eq_norm_sq,H.unit]
  have he : δ₃.κ (Placed M g x φ) = 1/(M.a x)^3 := by
    rw [Data.κ,hdq,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,LinearIsometryEquiv.norm_map]
    change 1 / (M.a x)^3 * ‖spin φ (M.n x)‖ = _
    rw [hu,mul_one]
  refine ⟨he,?_⟩
  rw [Data.normal,he,hdq,inv_smul_smul₀ hpos.ne']
end Revolved


end Corner.TubeChart
