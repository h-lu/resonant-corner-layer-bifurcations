module
public import Resonant.Orbit.Patch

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

variable {T P : Op S} {D : Param → Op S}
open Strip
variable {F : Plane → ℝ} {i₀ j₀ : Axis} {I : Finset Index}

def confining (S : Scale) : Op S :=
  square (B S.A) + ((1-S.d : ℝ) : ℂ) • square (J S.A)

def rotatedMass (S : Scale) (r : Param) : Op S :=
  confining S + (2:ℂ) • entry S (difference S r.1.1) 0 0

def energyProd (S : Scale) (g f : Wave) : Wave :=
  fun z x => (linear S (z,x) : ℂ) * sesq (g z x) (f z x)

lemma energy_int (hu : Represents v₀ U) (hw : Represents v₁ W) :
    Integrates (Function.uncurry (energyProd S U.val W.val)) ⟪v₀,confining S v₁⟫_ℂ := by
  simp only [confining,add_apply,smul_apply,inner_add_right,inner_scale_right,square_pair]
  apply ((Integrates.factor hu.weight hw.weight).add ((Integrates.factor hu.val hw.val).mul _)).congr
  exact fun p => Strip.weighted S U.val W.val p

lemma rotated_int (S : Scale) (hg : rapidWave g) (hf : rapidWave f) (r : Param) :
    Integrates (Function.uncurry (shift r.1 (energyProd S g f)))
      ⟪Meridian.lift S (move_rapid hg r),rotatedMass S r (Meridian.lift S (move_rapid hf r))⟫_ℂ := by
  have hu := lifted S (move_rapid hg r)
  have hw := lifted S (move_rapid hf r)
  rw [rotatedMass,add_apply,inner_add_right,smul_apply,inner_scale_right]
  apply ((energy_int hu hw).add ((Integrates.entry_int
    ((difference_uniform S).good r.1.1) hu hw 0 0).mul _)).congr
  intro p
  change (linear S (p+r.1) : ℂ) * Meridian.prod g f (p.1+r.1.1) (p.2+r.1.2) =
    (linear S p : ℂ) * Meridian.prod (move r g) (move r f) p.1 p.2 +
    2 * ((difference S r.1.1 p : ℂ) * Meridian.prod (move r g) (move r f) p.1 p.2)
  rw [prod_move]
  simp only [shift,linear,Prod.fst_add,difference,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [add_comm r.1.1]
  ring

lemma matched_mass (S : Scale) (r : Param) : Matches (confining S) (rotatedMass S r) r := by
  intro g f
  have hi := rotated_int S g.property f.property r
  have hj := energy_int (lifted S g.property) (lifted S f.property)
  have hp : ∀ z, Function.Periodic (energyProd S g.val f.val z) period := by
    intro z x
    simp only [energyProd,linear,g.property.2.1 z x,f.property.2.1 z x]
  have he := translated hp r.1
  rw [cyl_eq hi.integrable,cyl_eq (f := energyProd S g.val f.val) hj.integrable] at he
  have eq := (div_left_inj₀ period_ne).mp he
  exact hi.eq.symm.trans (eq.trans hj.eq)

lemma smooth_mass (S : Scale) : ContDiff ℝ ∞ (rotatedMass S) := by
  have he : ContDiff ℝ ∞ (fun r : Param => entry S (difference S r.1.1) 0 0) :=
    smooth_op (contDiff_const (c := ContinuousLinearMap.adjoint (slot S 0)))
      (smooth_op ((mult_difference S).comp (contDiff_fst.comp contDiff_fst))
        (contDiff_const (c := slot S 0)))
  exact contDiff_const.add ((smooth_scale (E := Op S) 2).comp he)



def rotateCentral (S : Scale) (M : Cylinder) (h : ℝ) (r : Param) : Op S :=
  square (axialOp S r) + (((h*M.ρ)^2 : ℝ) : ℂ) • square (X S.A) + rotatedMass S r

lemma matched_central (S : Scale) (M : Cylinder) (h : ℝ) (r : Param) :
    Matches (central S M h) (rotateCentral S M h r) r := by
  rw [central,add_assoc _ (square (B S.A))]
  exact ((matched_square S 1 r).add
    ((matched_square S 2 r).smul (((h*M.ρ)^2 : ℝ) : ℂ))).add (matched_mass _ _)

lemma smooth_central (S : Scale) (M : Cylinder) (h : ℝ) :
    ContDiff ℝ ∞ (rotateCentral S M h) :=
  (((smooth_square S).comp (smooth_axial S)).add contDiff_const).add (smooth_mass S)


end Corner.Orbit
