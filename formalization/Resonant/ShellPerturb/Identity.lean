module
public import Resonant.ShellPerturb.Profile

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}


lemma cauchy (hd : Geometry d) (hu : ContinuousOn u d.closed) (hw : ContinuousOn w d.closed) :
    |Pairing d u w| ≤ norm₂ d u * norm₂ d w := by
  let B : Base N := ⟨d,hd⟩
  have hu' := read_sample B hu
  have hw' := read_sample B hw
  rw [← pair_rep hu' hw',pair_inner,← measured B hu,← measured B hw]
  exact abs_real_inner_le_norm .. 

lemma unit (hm : Mode d h u b φ) : norm₂ d φ = 1 := by rw [norm₂,hm.2.1,Real.sqrt_one]

lemma pair_sub (hd : Geometry d) (hu : ContinuousOn u d.closed)
    (hp : ContinuousOn p d.closed) (hw : ContinuousOn w d.closed) :
    Pairing d (u-p) w = Pairing d u w - Pairing d p w := by
  simp only [Pairing,Pi.sub_apply,sub_mul]
  exact integral_sub (Counting.int hd (hu.mul hw)) (Counting.int hd (hp.mul hw))

lemma pair_sub_right (hd : Geometry d) (hu : ContinuousOn u d.closed)
    (hp : ContinuousOn p d.closed) (hw : ContinuousOn w d.closed) :
    Pairing d w (u-p) = Pairing d w u - Pairing d w p := by
  rw [symmetric,pair_sub hd hu hp hw,symmetric d u,symmetric d p]

lemma identity (hd : Geometry ((shell N).mean p)) (hh : 0 < h)
    (hu : ClassicalField ((shell N).mean p) (U h))
    (hm : Mode ((shell N).mean p) h (U h) b ψ) (hf : Mode (shell N) h (R h) μ φ) :
    (b-μ) * Pairing (shell N) ψ φ =
      Pairing (shell N) (change U R p h * φ) ψ := by
  let d := (shell N).mean p
  have he := mode_pair hd hh (classical_cont hu) (p := φ) hf.1 hm
  have hi : IntegrableOn (fun x => P d h (U h) φ x * ψ x) d.Ω :=
    Counting.int hd ((cont_P (meanBase hd) h hu hf.1).mul (classical_cont hm.1))
  have hj : IntegrableOn (fun x => φ x * ψ x) d.Ω :=
    Counting.int hd ((classical_cont hf.1).mul (classical_cont hm.1))
  change Pairing d (P d h (U h) φ) ψ = b * Pairing d φ ψ at he
  change (b-μ)*Pairing d ψ φ = Pairing d (change U R p h * φ) ψ
  rw [symmetric,sub_mul,← he,Pairing,Pairing,Pairing,← integral_const_mul,
    ← integral_sub hi (hj.const_mul μ)]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro x hx
  have ht := discrepancy (e := d) (G := U) hf hx
  rw [defect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ht
  change P d h (U h) φ x * ψ x - μ * (φ x * ψ x) = (Z d U h x - Z (shell N) R h x) * φ x * ψ x
  rw [← ht]
  ring


end Corner.ShellPerturb
