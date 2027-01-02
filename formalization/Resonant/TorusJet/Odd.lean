module
public import Resonant.TorusJet.Equation

@[expose] public noncomputable section
namespace Corner.TorusJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ} {n m j i : ℕ}
open NormalODE
variable {K : Set ℝ} {W : ShapeJets} {P : Revolution} {Y : ℝ → Cylinder} {w : Line}
  {z : ℝ} {p : ℝ × ℝ}
variable {y : Line}


lemma even_scaled (hv : Calibrated v) (a : ℝ) : Function.Even (scaled v.lower a) := by
  intro s
  rw [scaled,scaled,mul_neg,hv.lower.even]

lemma odd_source (hv : Calibrated v) (ha : 0 < a)
    (hs : ContDiff ℝ ∞ g) (hg : PolynomialGrowth g)
    (he : ∀ s, A (scaled v.lower a) g s =
      s^3*b*c + 0 + r*deriv (scaled v.lower a) s) : Function.Odd g := by
  have hV := even_scaled hv a
  have hr (t) : deriv (scaled v.lower a) (-t) = -deriv (scaled v.lower a) t := by
    have hd := congrArg (fun f => deriv f t) (show (fun s => scaled v.lower a (-s)) =
      scaled v.lower a from funext hV)
    simpa only [deriv_comp_neg,neg_eq_iff_eq_neg] using hd
  have hu : (fun t => g (-t)) = (fun t => (-1:ℝ)*g t) := by
    refine solve_tilt (f := fun s => A (scaled v.lower a) g (-s)) ha hv.lower hv.no_zero
      ((hs.comp contDiff_id.neg).of_le (by simp)) hg.reflect (A_reflect hV g)
      ((contDiff_const.mul hs).of_le (by simp)) (hg.constant_mul _) fun s => ?_
    rw [A_coeff,he,he,hr]
    ring
  exact fun s => by simpa using congrFun hu s

lemma first_odd (hv : Calibrated v) (hf : TorusFamily P) (hρ : ρ ∈ P.I)
    (hm : ModelSmooth M) (hw : ShapeReg W ρ) (hj : JetRecursion v P ρ M y W)
    (x : ℝ) (hg : PolynomialGrowth (slice W ρ x 1)) :
    Function.Odd (fun z => M.first z x) := by
  have he := equation hm hw hj x
  have hz := ((hf.2.2.2.2.2.2 ρ hρ).2 (y x)).2.2
  simp only [zeroth hj,hz] at he
  have hu := odd_source hv (inv_pos.mpr ((Strip.frame hm).pos x)) (hw.slice x 1) hg he
  intro z
  change M.first (-z) x = -M.first z x
  rw [hj.2.2.2.2.1,hj.2.2.2.2.1,mul_neg]
  exact hu _

lemma vanishes (hv : Calibrated v) (ho : ∀ x, Function.Odd (fun z => M.first z x)) :
    betaZero v M = 0 := by
  funext x
  have h := integral_neg_eq_self (fun z => M.first z x * (v.φ z)^2) volume
  have hs : ∀ z, M.first (-z) x = -M.first z x := ho x
  simp only [hs,hv.even _,neg_mul,integral_neg] at h
  rw [betaZero,show (∫ z, M.first z x * (v.φ z)^2) = 0 by linarith,mul_zero]
  rfl



theorem beta (hv : Calibrated v) (hf : TorusFamily P) (hk : K ⊆ P.I)
    (hs : InnerSum v P K Y) (hρ : ρ ∈ K) (hm : ModelSmooth (Y ρ)) :
    betaZero v (Y ρ) = 0 := by
  obtain ⟨y,W,_,_,_,_,_,_,hj,hw,hg,_⟩ := hs
  have hr : ShapeReg W ρ := fun j s x => (hw j ρ hρ s).2 x
  obtain ⟨C,hC,hu⟩ := hg 1 0
  refine vanishes hv fun x => first_odd hv hf (hk hρ) hm hr (hj ρ hρ).2.1 x ⟨C,hC,2,?_⟩
  intro s
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,slice,one_add_one_eq_two] using hu ρ hρ s x


end Corner.TorusJet
