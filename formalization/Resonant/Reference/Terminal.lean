module
public import Resonant.Reference.OuterIdentity

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}

def expo : ℝ := 3/2
def eps (h : ℝ) := h^expo

lemma expo_pos : 0 < expo := by norm_num [expo]
lemma eps_pos (hh : 0 < h) : 0 < eps h := Real.rpow_pos_of_pos hh _
lemma eps_sq (hh : 0 < h) : h^3 = eps h ^ 2 := by
  rw [eps,← Real.rpow_mul_natCast hh.le,show expo * (2:ℕ) = (3:ℕ) by norm_num [expo],
    Real.rpow_natCast]

def terminal (γ ρ : Field N) (Y : E N → Line) :=
  wave (nextFlux γ ρ Y) (pulse 1 1)

def correction (γ ρ : Field N) (W : Coeff N) (l : ℕ) (h : ℝ) (x : E N) :=
  (eps h)^(l+2) * sample ρ (eps h) (terminal γ ρ (W l)) x

def outside (p γ ρ : Field N) (W : Coeff N) (l : ℕ) (h : ℝ) :=
  partialOuter p ρ W l (eps h) + correction γ ρ W l h

lemma Packet.terminal (hy : Packet K Y) (hg : Positive K γ) (hr : Smooth K ρ) :
    Packet K (RefBuild.terminal γ ρ Y) :=
  Packet.wave (flux_reg hg hr (hy.at_line 0)) (Modes.wave _ le_rfl 1)

lemma terminal_line (γ ρ : Field N) (Y : E N → Line) (x : E N) :
    terminal γ ρ Y x 0 = 0 ∧ deriv (terminal γ ρ Y x) 0 = nextFlux γ ρ Y x := by
  constructor
  · simp [terminal,wave,pulse_linear.1]
  change deriv (nextFlux γ ρ Y x • pulse 1 1) 0 = _
  rw [deriv_scale _ (Modes.wave _ le_rfl 1).diff,Pi.smul_apply,pulse_linear.2,smul_eq_mul,mul_one]

variable {n : E N} {ε : ℝ}

lemma flux_normal (hg : 0 < γ x) (hn : gradient ρ x = -(γ x) • n) (p : Field N) :
    df p n x = γ x * flux γ ρ p x := by
  rw [flux,hn,map_smul,smul_eq_mul,df]
  field_simp

lemma normal_sample (hr : Smooth K ρ) (hy : Packet K Y) (hx : x ∈ K)
    (hz : ρ x = 0) (hg : 0 < γ x) (hn : gradient ρ x = -(γ x) • n)
    (hu : ‖n‖ = 1) (ε : ℝ) :
    df (sample ρ ε Y) n x =
      γ x * nextFlux γ ρ Y x - ε⁻¹ * γ x * deriv (Y x) 0 := by
  have hd : df ρ n x = -γ x := by
    rw [df,← inner_gradient_left,hn,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  rw [sample_partial hr hy.reg hx,hd]
  simp only [sample,hz,zero_div,rd,iteratedDeriv_one]
  change df (fun y => Y y 0) n x + _ = _
  rw [flux_normal hg hn]
  unfold nextFlux
  ring

lemma normal_add (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x) (r : ℝ) :
    df (fun x => p x + r * q x) n x = df p n x + r * df q n x := by
  have ht := (hp.differentiableAt (by simp)).hasFDerivAt.add
    ((hq.differentiableAt (by simp)).hasFDerivAt.const_mul r)
  exact DFunLike.congr_fun ht.fderiv _

lemma Outer.smooth (hw : Outer K γ ρ δ p q W) (hp : Smooth K p) (hr : Smooth K ρ)
    (l : ℕ) (ε : ℝ) : Smooth K (partialOuter p ρ W l ε) :=
  fun _ hx => (hp _ hx).add (contDiffAt_const.mul (sum_smooth hr
    (fun i => (hw.packet i).reg) l ε _ hx))

lemma partial_next (p ρ : Field N) (W : Coeff N) (l : ℕ) (ε : ℝ) :
    partialOuter p ρ W (l+1) ε = fun x => partialOuter p ρ W l ε x +
      ε^(l+2) * sample ρ ε (W (l+1)) x := by
  ext
  simp only [partialOuter,innerSum,trunc,Finset.sum_range_succ _ (l+1),sample,value,
    pow_succ ε (l+1)]
  ring

lemma Outer.top_deriv (hw : Outer K γ ρ δ p q W) (hp : Smooth K p) (hr : Smooth K ρ)
    (hx : x ∈ K) (hz : ρ x = 0) (hg : 0 < γ x) (hn : gradient ρ x = -(γ x) • n)
    (hu : ‖n‖ = 1) (hq : q x = -flux γ ρ p x) (l : ℕ) (hε : 0 < ε) :
    df (partialOuter p ρ W l ε) n x = ε^(l+1) * γ x * nextFlux γ ρ (W l) x := by
  induction l with
  | zero =>
    have he : partialOuter p ρ W 0 ε = fun z => p z + ε * sample ρ ε (W 0) z := by
      ext; simp [partialOuter,innerSum,trunc,value,sample]
    have hz' : deriv (W 0 x) 0 = flux γ ρ p x := by
      rw [hw.first]
      change deriv (q x • pulse 1 0) 0 = _
      rw [deriv_scale _ (Modes.wave _ le_rfl 0).diff,Pi.smul_apply,smul_eq_mul,pulse_one_deriv,hq]
      ring
    rw [he,normal_add (hp _ hx) (sample_smooth hr (hw.packet 0).reg ε _ hx),
      normal_sample hr (hw.packet 0) hx hz hg hn hu,hz',flux_normal hg hn]
    field_simp
    ring
  | succ l ih =>
    rw [partial_next,normal_add (hw.smooth hp hr l ε _ hx)
      (sample_smooth hr (hw.packet _).reg ε _ hx),ih,
      normal_sample hr (hw.packet (l+1)) hx hz hg hn hu,hw.neumann l x hx,pow_succ ε (l+1)]
    field_simp
    ring

lemma Outer.normal (hw : Outer K γ ρ δ p q W) (hp : Smooth K p) (hr : Smooth K ρ)
    (hg : Positive K γ) (hx : x ∈ K) (hz : ρ x = 0)
    (hn : gradient ρ x = -(γ x) • n) (hu : ‖n‖ = 1) (hq : q x = -flux γ ρ p x)
    (l : ℕ) (hh : 0 < h) : fderiv ℝ (outside p γ ρ W l h) x n = 0 := by
  let Y := terminal γ ρ (W l)
  have hy := (hw.packet l).terminal hg hr
  have hz' : nextFlux γ ρ Y x = 0 := by
    rw [nextFlux,show (fun y => Y y 0) = 0 from funext fun y => (terminal_line _ _ _ y).1]
    simp [flux]
  change df (fun y => partialOuter p ρ W l (eps h) y + (eps h)^(l+2) *
    sample ρ (eps h) Y y) n x = _
  have he := eps_pos hh
  rw [normal_add (hw.smooth hp hr l _ _ hx) (sample_smooth hr hy.reg _ _ hx),
    hw.top_deriv hp hr hx hz (hg.2 _ hx) hn hu hq l he,
    normal_sample hr hy hx hz (hg.2 _ hx) hn hu,hz',(terminal_line _ _ _ x).2,
    pow_succ (eps h) (l+1)]
  field_simp
  ring

end Corner.RefBuild
