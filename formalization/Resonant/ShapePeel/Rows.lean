module
public import Resonant.ShapePeel.Start

@[expose] public noncomputable section
namespace Corner.ShapePeel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}
open ShapeKinetic

def normalD (P : Revolution) (p : Plane) (_ : ℝ) : Row := ![-logZ P p 0,0,0]

def tangentD (P : Revolution) (p : Plane) (z : ℝ) : Row :=
  ![-logX P p 0,-(z * twist P p 0),0]

lemma normal_start (hf : TorusFamily P) (hi : I ⊆ P.I) (ho : IsOpen I) (i : Axis) :
    Start I (fun q p => normalRow P q p i) (fun _ _ => Strip.normal i)
      (fun p z => normalD P p z i) := by
  fin_cases i
  · have h := ((Start.moving (logZ_reg hf) hf.1 hi).shift.neg ho)
    rw [neg_zero] at h
    exact h
  · exact Start.constant I 1
  · exact Start.constant I 0

lemma tangent_start (hf : TorusFamily P) (hi : I ⊆ P.I) (ho : IsOpen I) (i : Axis) :
    Start I (fun q p => tangentRow P q p i) (fun _ _ => Strip.tangent i)
      (fun p z => tangentD P p z i) := by
  fin_cases i
  · have h := ((Start.moving (logX_reg hf) hf.1 hi).shift.neg ho)
    rw [neg_zero] at h
    exact h
  · have hz : Symbolic I (fun _ z => z) := by
      refine ⟨_,(Growing.monomial ho 1).congr ho ?_⟩
      intro p _ z
      exact (pow_one z).symm
    have ht := (((Start.fixed hz).mul (Start.moving (twist_reg hf) hf.1 hi) ho).shift.neg ho)
    rw [neg_zero] at ht
    have he : ShapeKinetic.shift P = step * (ShapeOrder.normal * slide (twist P)) := by
      unfold ShapeKinetic.shift
      rw [mul_assoc]
    change Start I (-(step * (ShapeOrder.normal * slide (twist P)))) 0 _ at ht
    rw [← he] at ht
    exact ht
  · exact Start.constant I 1

lemma zz_start (hf : TorusFamily P) (hi : I ⊆ P.I) :
    Start I (slide (zz P)) 1 (fun p z => z * deriv (zz P p) 0) := by
  apply (Start.moving (zz_reg hf) hf.1 hi).congr _ (fun _ _ => rfl)
  intro p hp
  exact funext fun _ => sub_eq_zero.mp (zz_zero hf _ (hi hp.1) p.2)

lemma xx_start (hf : TorusFamily P) (hi : I ⊆ P.I) :
    Start I (slide (xx P)) (rho^2) (fun p z => z * deriv (xx P p) 0) := by
  apply (Start.moving (xx_reg hf) hf.1 hi).congr _ (fun _ _ => rfl)
  intro p hp
  exact funext fun _ => sub_eq_zero.mp (xx_zero hf _ (hi hp.1) p.2)

def potentialD (B : Block v P) : Profile := fun p z =>
  (width P p 0)^2 * coef B 1 p z + z * deriv ((width P ^ 2) p) 0 * coef B 0 p z

lemma potential_start (B : Block v P) :
    Start (interior B.K) (ShapeKinetic.potential B) 0 (potentialD B) := by
  have hi := interior_subset.trans B.inside
  have ho : IsOpen (interior B.K) := isOpen_interior
  have hr : Start (interior B.K) (raw B) (coef B 0) (coef B 1) :=
    ⟨_,raw_source B,fun _ _ => rfl,fun _ _ => rfl⟩
  have hw := ShapeKinetic.square (width_reg B.family)
  have ha := (Start.moving hw B.family.1 hi).mul hr ho
  have hb : Symbolic (interior B.K) (fun _ z => 2 * v.lower z) := by
    obtain ⟨m,hm⟩ := (raw_source B).reg 0
    have hh : Growing (interior B.K) 0 (fun p _ => (width P p 0)^2) := by
      have hg := Growing.fixed (hw.cut 0)
      exact ⟨hg.both.restrict (prod_mono hi (subset_univ _)),fun _ hr => hg.periodic _ (hi hr)⟩
    refine ⟨_,(hh.mul hm ho).congr ho fun p hp z => ?_⟩
    exact (coef_center B ⟨hi hp.1,trivial⟩ z).symm
  apply (ha.sub (Start.fixed hb) ho).congr
  · intro p hp
    exact funext fun z => sub_eq_zero.mpr (coef_center B ⟨hi hp.1,trivial⟩ z)
  rw [sub_zero]
  exact fun _ _ => rfl

end Corner.ShapePeel
