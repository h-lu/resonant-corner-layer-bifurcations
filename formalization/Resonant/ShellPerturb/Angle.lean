module
public import Resonant.ShellPerturb.Matrix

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


lemma quad_symmetric (p q : Field N) : quad p q = quad q p := by
  rw [quad,quad,br,br,mul_assoc,mul_assoc,mul_comm p]

lemma quad_sub (hN : 3 ≤ N) (hp : Continuous p) (hq : Continuous q) (hw : Continuous w) :
    quad (p-q) w = quad p w - quad q w := by
  apply mul_left_cancel₀ (prev_pos hN).ne'
  rw [mul_sub,quad_br hN (hp.sub hq) hw,quad_br hN hp hw,quad_br hN hq hw,mul_sub (Harmonic.axis _),
    br_sub (by omega) ((axis_reg _).continuous.mul hp) ((axis_reg _).continuous.mul hq)
      ((axis_reg _).continuous.mul hw),br_sub (by omega) hp hq hw]
  ring

lemma orth_br (hN : 2 ≤ N) (hy : OnDegree l Y) (hq : OnDegree l q) :
    br Y (q - br Y q • Y) = 0 ∧
    br (q - br Y q • Y) (q - br Y q • Y) = 1 - br Y q ^ 2 := by
  have hc := hy.solid.reg.continuous
  have ht := hq.solid.reg.continuous
  have hp : Continuous (br Y q • Y) := continuous_const.smul hc
  have ho : br Y (q - br Y q • Y) = 0 := by
    rw [br_comm,br_sub hN ht hp hc,br_smul,hy.normalized,br_comm q,mul_one,sub_self]
  refine ⟨ho,?_⟩
  rw [br_sub hN ht hp (ht.sub hp),br_smul,ho,br_comm,br_sub hN ht hp ht,
    br_smul,hq.normalized]
  ring

lemma orth_quad (hN : 3 ≤ N) (hl : 1 ≤ l) (hy : Zonal N l Y) (hq : OnDegree l q) :
    quad (q - br Y q • Y) (q - br Y q • Y) = quad q q - value N l * br Y q ^ 2 := by
  have hc := hy.1.continuous
  have ht := hq.solid.reg.continuous
  have hp : Continuous (br Y q • Y) := continuous_const.smul hc
  have ho := (orth_br (by omega) (zonal_unit hy) hq).1
  have hs := hq.solid.sub ((zonal_unit hy).solid.smul (br Y q))
  rw [quad_sub hN ht hp (ht.sub hp),quad_smul,zonal_value hN hl hy hs,ho,quad_symmetric,
    quad_sub hN ht hp ht,quad_smul,zonal_value hN hl hy hq.solid]
  ring

lemma deficit (hN : 3 ≤ N) (hl : 1 ≤ l) (hy : Zonal N l Y) (hq : OnDegree l q) :
    gapConstant N/(l:ℝ)^2 * (1 - br Y q ^ 2) ≤ value N l - quad q q := by
  obtain ⟨ho,he⟩ := orth_br (by omega) (zonal_unit hy) hq
  have hs := hq.solid.sub ((zonal_unit hy).solid.smul (br Y q))
  have h := zonal_gap hN hl hy hs ho
  rw [orth_quad hN hl hy hq,he] at h
  linarith


end Corner.ShellPerturb
