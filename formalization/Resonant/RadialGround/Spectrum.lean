module
public import Resonant.ShellRadial.Lowest
public import Resonant.Reduce.Basis

@[expose] public noncomputable section
namespace Corner.RadialGround
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}

def dot (N : ℕ) (f g : Line) := radialInt N (f*g)

lemma dot_comm (N : ℕ) (f g : Line) : dot N f g = dot N g f := by
  rw [dot,dot,mul_comm]

lemma dot_smul (N : ℕ) (f g : Line) (c : ℝ) : dot N (c • f) g = c * dot N f g := by
  rw [dot,smul_mul_assoc,rad_smul,dot]

lemma dot_sub (N : ℕ) (hf : ContinuousOn f band) (hg : ContinuousOn g band) (hu : ContinuousOn u band) :
    dot N (f-g) u = dot N f u - dot N g u := by
  rw [dot,sub_mul,rad_sub N (hf.mul hu) (hg.mul hu),dot,dot]

lemma dot_pos (N : ℕ) (hf : ContinuousOn f band) (h₀ : ∃ r ∈ band, f r ≠ 0) :
    0 < dot N f f := rad_square_pos N hf h₀

lemma dot_nonneg (N : ℕ) (f : Line) : 0 ≤ dot N f f :=
  rad_nonneg N fun _ _ => mul_self_nonneg _

structure Spectrum (N : ℕ) (h L : ℝ) (V : Line) where
  val : ℕ → ℝ
  vec : ℕ → Line
  mono : Monotone val
  eqn : ∀ i, Channel N h L V (val i) (vec i)
  parseval : ∀ f g, ContinuousOn f band → ContinuousOn g band →
    HasSum (fun i => dot N f (vec i) * dot N g (vec i)) (dot N f g)

open Folds Reduce
def base (N : ℕ) (hN : 2 ≤ N) : Base N := ⟨shell N,geometry hN⟩

lemma res_coeff (hN : 2 ≤ N) (S : Resolution (base N hN) h F)
    (hf : ContinuousOn f band) (hp : Solid l p) (i : ℕ) :
    S.coeff i (res _ (lift_cont hf hp.reg.continuous.continuousOn)) =
      dot N f (ShellRadial.coeff p (S.fields i)) := by
  rw [Resolution.coeff,Folds.pair_comm,pair_rep (f := angularLift f p) (fun _ => rfl) (S.field_eq i)]
  exact test_pair hN hf hp.reg.continuous.continuousOn (Nonlinear.classical_cont (S.mode i).1)

theorem exists_spectrum (hN : 3 ≤ N) (hh : 0 < h) (hV : radialPotential F h V₀)
    (hc : ContinuousOn V₀ band) (hF : ClassicalField (shell N) F) (l : ℕ) :
    Nonempty (Spectrum N h (h^2*eigen N l) V₀) := by
  have hn : 2 ≤ N := by omega
  obtain ⟨S⟩ := resolution (base N hn) hh hF
  obtain ⟨p,hp,hu⟩ : ∃ p : Field N, Solid l p ∧ Angular.br p p = 1 := by
    have hz := zonal hN l
    refine ⟨_,⟨hz.1,hz.2.1,hz.2.2.1⟩,?_⟩
    simpa only [Angular.br,avg,Pi.mul_apply,sq] using hz.2.2.2.2.1
  refine ⟨S.val,fun i => ShellRadial.coeff p (S.fields i),S.spec.mono,
    fun i => ShellRadial.project hn hh hV hc (S.mode i) hp,?_⟩
  intro f g hf hg
  have he := S.parseval (res _ (lift_cont hf hp.reg.continuous.continuousOn))
    (res _ (lift_cont hg hp.reg.continuous.continuousOn))
  simp only [res_coeff hn S hf hp,res_coeff hn S hg hp] at he
  rw [pair_rep (f := angularLift f p) (g := angularLift g p) (fun _ => rfl) (fun _ => rfl)] at he
  change HasSum _ (Pairing (shell N) (angularLift f p) (angularLift g p)) at he
  rw [lift_pair hn hf hg hp.reg.continuous.continuousOn hp.reg.continuous.continuousOn,hu,mul_one] at he
  exact he


end Corner.RadialGround
