module
public import Resonant.ShellPerturb.Normalize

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

variable {A : Resolution B h u} {y₀ z₀ w₀ : X B}


lemma exact_pair (T : Part A {μ} n) (hp : 0 < a)
    (hy : Realizes B ψ y₀) (hf : Realizes B φ (a⁻¹ • T.cut y₀))
    (hm : Mode B.d h u μ w) :
    Pairing B.d ψ w = a * Pairing B.d φ w := by
  have hw := read_sample B (classical_cont hm.1)
  have ha := sample_acts B A.pos A.reg hm
  rw [← base_sample A] at ha
  rw [← pair_rep hy hw,← pair_rep hf hw,cut_pair T ha,map_smul,smul_apply,
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

structure Approx (d : Data N) (h : ℝ) (u : Field N) (μ ε : ℝ) (ψ φ : Field N) (a : ℝ) : Prop where
  mode : Mode d h u μ φ
  near : |1-a| ≤ ε
  close : norm₂ d (ψ-φ) ≤ 2*ε
  exact_pair : ∀ w, Mode d h u μ w → Pairing d ψ w = a * Pairing d φ w

lemma approximate (A : Resolution B h (F h)) (hq : Quasi B h F b ψ s)
    (hn : Pairing B.d ψ ψ = 1) (hr : 0 < r) (hs : s ≤ r*ε) (he : ε < 1)
    (hg : ∀ c, Level B.d h (F h) c → c ≠ μ → r ≤ |c-b|) :
    ∃ φ a, Approx B.d h (F h) μ ε ψ φ a := by
  obtain ⟨T⟩ := part A {μ} bddAbove_singleton
  let y := sample B ψ
  let a := ‖emb B (T.cut y)‖
  have hy : Realizes B ψ y := read_sample B (classical_cont hq.field)
  have hm : ‖emb B y‖ = 1 := by rw [show y = sample B ψ from rfl,measured B
    (classical_cont hq.field),norm₂,hn,Real.sqrt_one]
  have ht : ‖emb B (y - T.cut y)‖ ≤ ε := by
    refine (mul_le_mul_iff_right₀ hr).mp ?_
    exact (outside_bound T (hq.action A) hr fun j => hg _ ⟨_,A.mode j⟩).trans (hq.error.trans hs)
  have hc := near_unit hm (show ‖emb B (T.cut y)‖ = a from rfl) ht
  have hp : 0 < a := by linarith [(abs_le.mp hc).2]
  obtain ⟨φ,hφ,hf⟩ := renorm (cut_acts T y) rfl hp
  refine ⟨φ,a,hφ,hc,?_,fun w hw => exact_pair T hp hy hf hw⟩
  have hv := hy.sub hf
  rw [norm₂,← pair_rep hv hv,pair_self,Real.sqrt_sq (norm_nonneg _)]
  exact near_normalized hm rfl ht hp


end Corner.ShellPerturb
