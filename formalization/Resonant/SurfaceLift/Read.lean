module
public import Resonant.SurfaceLift.Lower

@[expose] public noncomputable section
namespace Corner.SurfaceLift
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy Rep)
open Compression (lift lift_at lift_out inside lift_near)
variable {B : Sheet N} {A L M : ℝ} {ξ ζ : B.space} {v₁ v₂ : Space B.hd}

variable {T₀ : Collar B.d}

def Couple (B : Sheet N) (T : Collar B.d) (χ : Line) (ξ : B.space)
    (v : Space B.hd) (f : Field N) :=
  B.Reads ξ f ∧ Represents v (fieldJet (bump T B.D χ f))

lemma couple (hc : Cut χ B.d.r₀) (hξ : B.Reads ξ f) (T : Collar B.d) :
    ∃ v, Couple B T χ ξ v f := by
  have hg := smooth B.hd B.label T hc hξ.1
  obtain ⟨v,hv⟩ := classical B.hd (f := bump T B.D χ f)
    (fun _ _ => hg.contDiffAt.of_le (by decide))
  exact ⟨v,hξ,hv⟩

lemma surface_norm (hξ : B.Reads ξ f) :
    ‖ξ‖^2 = ∫ y in B.D, surface B.d f y ∂area N := by
  rw [B.norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  have he : Rep B.d ξ.val f := hξ
  have hh : ContinuousOn (grad B.d f) B.D := Surface.grad_cont B.hd B.label he.1
  have h₀ := Surface.integral B.hd B.label (he.1.cont.fun_pow 2)
  have h₁ := Surface.integral B.hd B.label (hh.norm.fun_pow 2)
  simp only [surface,integral_add (f := fun y => f y ^ 2) (g := fun y => ‖grad B.d f y‖ ^ 2) h₀ h₁]
  refine (congrArg₂ (· + ·) (he.pair he) (he.dirichlet he)).trans ?_
  simp [surfacePair,energy,sq]

lemma Couple.upper (hc : Cut χ B.d.r₀) (hb : Bounds T₀ χ M) (he : Couple B T₀ χ ξ v₁ f) :
    ‖v₁‖^2 ≤ price B.d M * ‖ξ‖^2 := by
  rw [he.2.norm,surface_norm he.1]
  exact SurfaceLift.upper B.hd B.label hc hb he.1.1

lemma Couple.lower (hc : Cut χ B.d.r₀) (ha : ∀ y ∈ B.d.surface, a ≤ size B.d χ y)
    (he : Couple B T₀ χ ξ v₁ f) : a * ‖B.J ξ‖^2 ≤ ‖J B.hd v₁‖^2 := by
  have hu : Rep B.d ξ.val f := he.1
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,J_val,inner_ae he.2.1 he.2.1,
    show ⟪B.J ξ,B.J ξ⟫ = surfacePair B.D f f from hu.pair hu]
  exact SurfaceLift.lower B.hd B.label T₀ hc hu.1 ha

lemma Couple.sub (hc : Cut χ B.d.r₀) (he : Couple B T₀ χ ξ v₁ f)
    (hh : Couple B T₀ χ ζ v₂ g) : Couple B T₀ χ (ξ-ζ) (v₁-v₂) (f-g) := by
  have h₁ : Rep B.d ξ.val f := he.1
  have h₂ : Rep B.d ζ.val g := hh.1
  refine ⟨?_,?_,?_⟩
  · have hz := h₁.add B.measurable (h₂.smul B.measurable (-1))
    simp only [neg_one_smul,← sub_eq_add_neg] at hz
    exact hz
  · change ⇑(TauCeti.W1p.value (v₁-v₂)) =ᵐ[volume.restrict B.d.Ω] bump T₀ B.D χ (f-g)
    rw [← J_val,map_sub,J_val,J_val,bump_sub]
    exact (Lp.coeFn_sub ..).trans (he.2.1.sub hh.2.1)
  change ⇑(TauCeti.W1p.gradient (v₁-v₂)) =ᵐ[volume.restrict B.d.Ω] gradient (bump T₀ B.D χ (f-g))
  rw [← G_val,map_sub,G_val,G_val,bump_sub]
  refine (Lp.coeFn_sub ..).trans ((he.2.2.sub hh.2.2).trans ?_)
  have ha := (smooth B.hd B.label T₀ hc he.1.1).differentiable (by decide)
  have hb := (smooth B.hd B.label T₀ hc hh.1.1).differentiable (by decide)
  filter_upwards with x
  change gradient _ x - gradient _ x = _
  rw [gradient,gradient,gradient,fderiv_sub (ha x) (hb x),map_sub]

end Corner.SurfaceLift
