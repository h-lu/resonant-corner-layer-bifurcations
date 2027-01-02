module
public import Resonant.FibreJet.Odd
public import Resonant.ShapeLimit.Taylor

@[expose] public noncomputable section
namespace Corner.FibreJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (second radial_second)
open ShapeDefect (trunc_congr base_eq drs dxs Prefix qterm pterm q_order p_order)
open FibreShape (height Positive radial_height)
variable {l : ℕ}
variable {L : Drift P}

def gauge (P : Revolution) (l : ℕ) : Profile :=
  fun p r => (l:ℝ) * (l - 2:ℝ) / 8 / height P p r ^ 2

lemma reg_gauge (hf : TorusFamily P) (hp : Positive P) (l : ℕ) :
    Radial P.I (gauge P l) := by
  refine ⟨fun p h => contDiffAt_const.div (((radial_height hf).smooth p h).pow 2)
    (pow_ne_zero 2 (FibreShape.pos hp h).ne'),?_⟩
  intro ρ hr x
  funext r
  simp only [gauge,(radial_height hf).periodic _ hr]

def shift (F : Profile) : ℕ → Profile
  | 0 => 0
  | 1 => 0
  | n+2 => fun p s => s^n * iteratedDeriv n (F p) 0 / n.factorial

def corrected (S : ℕ → Profile) (F : Profile) (n : ℕ) := S n + shift F n

lemma growth (hf : Radial K F) (ho : IsOpen K) (n : ℕ) :
    Growing K (1+n : ℤ) (shift F n) := by
  match n with
  | 0 | 1 => exact Growing.zero ..
  | n+2 =>
    have h := (Growing.monomial ho n).mul (Growing.fixed (hf.cut n)) ho
    apply ((h.scale_by ho (n.factorial:ℝ)⁻¹).mono (by omega : (n:ℤ)+0 ≤ 1+↑(n+2))).congr ho
    rintro ⟨ρ,x⟩ _ s
    simp only [shift,Pi.mul_apply,coeff,Function.uncurry_apply_pair]
    ring

lemma Profiles.adjust (hs : Profiles v L S) (hv : Calibrated v) (hf : TorusFamily P)
    (hg : Radial P.I F) : ShapeDefect.AxialProfiles v P (corrected S F) := by
  refine ⟨fun n => (hs.data _).add (growth hg hf.1 n) hf.1,by simp [corrected,shift,hs.zero],?_⟩
  intro ρ hr x
  simpa only [corrected,shift,add_zero] using hs.odd hv hf (p := (ρ,x)) ⟨hr,trivial⟩

lemma shift_trunc (S : ℕ → Profile) (F : Profile) (n : ℕ) (p : Plane) (s h : ℝ) :
    trunc (n+3) (corrected S F) p s h =
      trunc (n+3) S p s h + h^2 * ShapeLimit.poly (F p) n (h*s) := by
  induction n with
  | zero =>
    simp [trunc_at,Finset.sum_range_succ,corrected,shift,ShapeLimit.poly]
    ring
  | succ n ih =>
    rw [show n.succ+3 = n+3+1 by omega,trunc_next,trunc_next _ S,ih,
      show ShapeLimit.poly (F p) (n+1) (h*s) = ShapeLimit.poly (F p) n (h*s) +
        (h*s)^(n+1) * iteratedDeriv (n+1) (F p) 0 / (n+1).factorial from Finset.sum_range_succ _ _]
    simp only [corrected,Pi.add_apply,show n+3 = n+1+2 by omega,shift,mul_pow,pow_succ]
    ring

end Corner.FibreJet
