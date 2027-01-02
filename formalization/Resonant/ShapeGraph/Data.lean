module
public import Resonant.InverseSquare.Block
public import TauCeti.Topology.EMetricSpace.Lipschitz

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}


def mainTerm (A : ℝ) (n m : ℕ) (x h : ℝ) := (h*x*n)^2 + (h*m)^2 - A

lemma main_eq (v : Normal) (M : Cylinder) (n m : ℕ) (h : ℝ) :
    mainTerm v.a n m M.ρ h = energy v M n m h :=
  (energy_eq ..).symm

lemma main_h (x : ℝ) : HasDerivAt (mainTerm A n m x)
    (2*h*((x*n)^2+(m:ℝ)^2)) h := by
  have hd := (((((hasDerivAt_id' h).mul_const x).mul_const (n:ℝ)).pow 2).add
    (((hasDerivAt_id' h).mul_const (m:ℝ)).pow 2)).sub_const A
  convert hd using 1
  · rfl
  norm_num
  ring

lemma main_x (h : ℝ) : HasDerivAt (fun x => mainTerm A n m x h)
    (2*x*(h*n)^2) x := by
  have hd := (((((hasDerivAt_id' x).const_mul h).mul_const (n:ℝ)).pow 2).add_const
    ((h*m)^2)).sub_const A
  convert hd using 1
  · rfl
  norm_num
  ring

def Slope (f : Line) (x w r : ℝ) :=
  DifferentiableAt ℝ f x ∧ |x * deriv f x - w| ≤ r

lemma avg_bound (ha : |a-w| ≤ r) (hb : |b-w| ≤ r) : |(a+b)/2-w| ≤ r := by
  rw [abs_le] at *
  constructor <;> linarith

lemma Slope.mid (hf : Slope f x w r) (hg : Slope g x w r) :
    Slope (fun t => (f t+g t)/2) x w r := by
  have hd := (hf.1.hasDerivAt.add hg.1.hasDerivAt).div_const 2
  refine ⟨hd.differentiableAt,?_⟩
  rw [show deriv (fun t => (f t+g t)/2) x = _ from hd.deriv,← mul_div_assoc,mul_add]
  exact avg_bound hf.2 hg.2

def rem (A : ℝ) (n m : ℕ) (F : ℝ → Line) (x h : ℝ) := F x h - mainTerm A n m x h

structure Info (K : Set ℝ) (A r C ε : ℝ) (n m : ℕ) (F : ℝ → Line) : Prop where
  lip : LocallyLipschitzOn (K ×ˢ Ioo 0 ε) (Function.uncurry F)
  close : ∀ x ∈ K, ∀ h ∈ Ioo 0 ε, |mainTerm A n m x h| < r → |rem A n m F x h| ≤ C*h^2
  vertical : ∀ x ∈ K, ∀ᵐ h ∂volume.restrict (Ioo 0 ε), |mainTerm A n m x h| < r →
    Slope (F x) h (2*(mainTerm A n m x h+A)) (C*h^2)
  horizontal : ∀ h ∈ Ioo 0 ε, ∀ᵐ x ∂volume.restrict K, |mainTerm A n m x h| < r →
    Slope (fun y => F y h) x (2*(h*x*n)^2) (C*h^2)

lemma Info.mid (hf : Info K A r C ε n m F) (hg : Info K A r C ε n m G) :
    Info K A r C ε n m (fun x h => (F x h+G x h)/2) := by
  refine ⟨?_,fun x hx h hh he => avg_bound (hf.close x hx h hh he) (hg.close x hx h hh he),?_,?_⟩
  · have ht : ContDiff ℝ 1 (fun t : ℝ => t/2) := by fun_prop
    exact ht.locallyLipschitz.comp_locallyLipschitzOn (hf.lip.add hg.lip)
  · intro x hx
    filter_upwards [hf.vertical x hx,hg.vertical x hx] with h h₁ h₂ he
    exact (h₁ he).mid (h₂ he)
  intro h hh
  filter_upwards [hf.horizontal h hh,hg.horizontal h hh] with x h₁ h₂ he
  exact (h₁ he).mid (h₂ he)


end Corner.ShapeGraph
