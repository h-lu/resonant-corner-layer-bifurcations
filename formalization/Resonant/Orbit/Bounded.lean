module
public import Resonant.Orbit.Lift

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}
open scoped BoundedContinuousFunction ENNReal
variable {F G : Plane → ℝ}


def bMap : (Plane →ᵇ ℂ) →L[ℂ] Strip.LInf := by
  let B : (Plane →ᵇ ℂ) →ₗ[ℂ] Strip.LInf :=
    { toFun := fun f => MemLp.toLp f f.memLp_top
      map_add' := fun f g => MemLp.toLp_add f.memLp_top g.memLp_top
      map_smul' := fun s f => MemLp.toLp_const_smul s f.memLp_top }
  refine B.mkContinuous 1 fun f => ?_
  rw [one_mul,Lp.norm_def,eLpNorm_exponent_top (Lp.memLp _).aestronglyMeasurable]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound (C := ‖f‖) ?_)).trans_eq (ENNReal.toReal_ofReal (norm_nonneg f))
  have ha : ⇑(B f) =ᵐ[meridianMeasure] f := f.memLp_top.coeFn_toLp
  filter_upwards [ha] with p hp
  rw [hp]
  exact f.norm_coe_le_norm p

lemma bMap_ae (f : Plane →ᵇ ℂ) : ⇑(bMap f) =ᵐ[meridianMeasure] f :=
  f.memLp_top.coeFn_toLp

lemma bMap_eq (f : Plane →ᵇ ℂ) (he : ∀ p, f p = (F p:ℂ)) :
    bMap f = Strip.bounded F := by
  have hr : ⇑(bMap f) =ᵐ[meridianMeasure] Strip.coeffFn F :=
    (bMap_ae f).trans (Eventually.of_forall he)
  have hg : Strip.Good F := (Lp.memLp _).ae_eq hr
  exact Lp.ext (hr.trans hg.read.symm)

def actL : (Plane →ᵇ ℂ) →L[ℂ] H →L[ℂ] H := Strip.multiply.comp bMap

lemma actL_rep (f : Plane →ᵇ ℂ) (hg : Rep y g) :
    Rep (actL f y) (fun z x => f (z,x)*g z x) := by
  rw [actL,ContinuousLinearMap.comp_apply,Strip.multiply,ContinuousLinearMap.holderL_apply_apply]
  refine EventuallyEq.trans ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder _ _) ?_
  filter_upwards [bMap_ae f,hg] with p hp hq
  simp [hp,hq,Function.uncurry]

lemma Uniform.mult {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → Plane → ℝ}
    (hG : Uniform G) : ContDiff ℝ ∞ (fun q => Strip.mult (G q)) := by
  let L := Complex.ofRealCLM.compLeftContinuousBounded Plane
  have he : (fun q => Strip.mult (G q)) = actL ∘ L ∘ hG.bcf := by
    funext q
    exact congrArg Strip.multiply (bMap_eq _ (F := G q) (fun _ => rfl)).symm
  rw [he]
  exact (actL.restrictScalars ℝ).contDiff.comp (L.contDiff.comp hG.contDiff)


end Corner.Orbit
