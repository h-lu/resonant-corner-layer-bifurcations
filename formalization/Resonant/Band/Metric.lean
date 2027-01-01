module
public import Resonant.Band.Germ

@[expose] public noncomputable section
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


def physical (M : Cylinder) (p : Plane) := (p.1*M.a p.2,p.2)
def bval (M : Cylinder) := Function.uncurry M.b ∘ physical M
def cval (M : Cylinder) := Function.uncurry M.c ∘ physical M
def uval (M : Cylinder) := Function.uncurry M.U ∘ physical M
def zz (M : Cylinder) (p : Plane) := (bval M p / M.a p.2)^2
def xx (M : Cylinder) (p : Plane) := (M.ρ*bval M p / (M.a p.2*cval M p))^2
def src (M : Cylinder) (p : Plane) := bval M p ^ 2 / uval M p
def logw (M : Cylinder) (p : Plane) := Real.log (uval M p)
def slope (M : Cylinder) (p : Plane) := deriv M.a p.2 / M.a p.2

variable (H : Strip.Frame M)
include H

lemma phys : ContDiff ℝ ∞ (physical M) :=
  (contDiff_fst.mul (H.sm.comp contDiff_snd)).prodMk contDiff_snd

lemma b_smooth : Smooth (bval M) := by
  refine ⟨fun t x => ?_,Eventually.of_forall fun _ _ => (H.bs.comp (phys H)).contDiffAt⟩
  simp only [bval,Function.comp_apply,Function.uncurry_apply_pair,physical,H.per x,H.bp _ x]

lemma c_smooth : Smooth (cval M) := by
  refine ⟨fun t x => ?_,?_⟩
  · simp only [cval,Function.comp_apply,Function.uncurry_apply_pair,physical,H.per x,H.cp _ x]
  filter_upwards [H.near] with t ht x
  exact (H.cs (p := physical M (t,x)) (ht x).2).comp (t,x) (phys H).contDiffAt

lemma u_smooth : Smooth (uval M) := by
  refine ⟨fun t x => ?_,?_⟩
  · simp only [uval,Function.comp_apply,Function.uncurry_apply_pair,physical,H.per x,H.up _ x]
  filter_upwards [H.near] with t ht x
  exact (H.uc (p := physical M (t,x)) (ht x).1 (ht x).2).2.comp (t,x) (phys H).contDiffAt

lemma u_pos : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < uval M (t,x) := by
  filter_upwards [H.near] with t ht x
  exact (H.uc (p := physical M (t,x)) (ht x).1 (ht x).2).1

lemma zz_smooth : Smooth (zz M) := by
  refine ⟨fun t x => congrArg (· ^ 2) (((b_smooth H).per t |>.div H.per) x),?_⟩
  filter_upwards [(b_smooth H).reg] with t ht x
  exact ((ht x).div (H.sm.comp contDiff_snd).contDiffAt (H.pos x).ne').pow _

lemma xx_smooth : Smooth (xx M) := by
  refine ⟨fun t x => ?_,?_⟩
  · simp only [xx,(b_smooth H).per t x,(c_smooth H).per t x,H.per x]
  filter_upwards [(b_smooth H).reg,(c_smooth H).reg,H.near] with t ht hu hv x
  exact ((contDiffAt_const.mul (ht x)).div ((H.sm.comp contDiff_snd).contDiffAt.mul (hu x))
    (mul_pos (H.pos x) (hv x).2).ne').pow _

lemma src_smooth : Smooth (src M) := by
  refine ⟨fun t x => by simp only [src,(b_smooth H).per t x,(u_smooth H).per t x],?_⟩
  filter_upwards [(b_smooth H).reg,(u_smooth H).reg,u_pos H] with t ht hu hv x
  exact ((ht x).pow 2).div (hu x) (hv x).ne'

lemma log_smooth : Smooth (logw M) := by
  refine ⟨fun t x => congrArg Real.log ((u_smooth H).per t x),?_⟩
  filter_upwards [(u_smooth H).reg,u_pos H] with t ht hu x
  exact (ht x).log (hu x).ne'

lemma slope_smooth : Smooth (slope M) :=
  ⟨fun _ => H.ap'.div H.per,Eventually.of_forall fun _ x =>
    (H.sm'.comp contDiff_snd).contDiffAt.div (H.sm.comp contDiff_snd).contDiffAt (H.pos x).ne'⟩


end Corner.Band
