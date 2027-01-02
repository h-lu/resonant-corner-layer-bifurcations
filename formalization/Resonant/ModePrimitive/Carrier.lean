module
public import Resonant.ModeCut.Local

@[expose] public noncomputable section
namespace Corner.ModePrimitive
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open SlowEnergy (Thin price price_nn)
variable {f₁ g₁ f₂ g₂ : Wave}

def shift (z : ℤ) := Complex.I*(z:ℂ)

lemma conjugate (z : ℤ) : conj (shift z) = -shift z := by simp [shift]

lemma distance (z k : ℤ) : ‖shift z - shift k‖ = |(z:ℝ)-k| := by
  rw [shift,shift,← mul_sub,norm_mul,Complex.norm_I,one_mul,
    ← Complex.ofReal_intCast,← Complex.ofReal_intCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

lemma harmonic (S : Scale) (q : Meridian.Index) :
    dx (basisFn S.L q) = shift q.2 • basisFn S.L q :=
  funext fun z => funext fun x => basis_x S.L q z x

lemma add (S : Scale) (hf : rapidWave f) (hg : rapidWave g) :
    Meridian.lift S (add_rapid hf hg) = Meridian.lift S hf + Meridian.lift S hg := by
  symm
  apply lift_ext
  rw [map_add,J_lift,J_lift]
  exact (read (Meridian.mem hf)).add (read (Meridian.mem hg))

lemma smul (S : Scale) (hf : rapidWave f) (α : ℂ) :
    Meridian.lift S (smul_rapid hf α) = α • Meridian.lift S hf := by
  symm
  apply lift_ext
  rw [map_smul,J_lift]
  exact (read (Meridian.mem hf)).smul _

lemma zero (S : Scale) : Meridian.lift S zero_rapid = 0 := by
  symm
  apply lift_ext
  rw [map_zero]
  exact Rep.zero

lemma x_zero : dx (0:Wave) = 0 := by
  funext z x
  exact (hasDerivAt_const x (0:ℂ)).deriv

lemma single (hu : u ∈ spanModes S I) (hz : ∀ q ∈ I, q.2 = z) :
    ∃ f, ∃ hf : rapidWave f, u = Meridian.lift S hf ∧ dx f = shift z • f := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨q,hq,rfl⟩ := hu
    exact ⟨_,test S.L q,rfl,by rw [harmonic S q,hz q hq]⟩
  | zero => exact ⟨_,zero_rapid,(zero S).symm,by rw [x_zero,smul_zero]⟩
  | add u w _ _ hu hw =>
    obtain ⟨f,hf,rfl,hx⟩ := hu
    obtain ⟨g,hg,rfl,hy⟩ := hw
    exact ⟨_,add_rapid hf hg,(add S hf hg).symm,by rw [Ripple.add_x hf hg,hx,hy,smul_add]⟩
  | smul α u _ hu =>
    obtain ⟨f,hf,rfl,hx⟩ := hu
    exact ⟨_,smul_rapid hf α,(smul S hf α).symm,by rw [Ripple.smul_x hf,hx,smul_comm]⟩

lemma coeff_x (S : Scale) (hf : rapidWave f) (q : Meridian.Index) :
    coeff (Meridian.lift S (dx_rapid hf)) q = shift q.2 * coeff (Meridian.lift S hf) q := by
  have he := Words.skew .angle (test S.L q) hf
  change bracket (dx _) f + bracket _ (dx f) = 0 at he
  rw [harmonic S q,Compass.left_mul (test S.L q) hf,conjugate] at he
  rw [ModeCut.coeff,ModeCut.coeff,J_lift,J_lift,(vector_rep S.L q).scalar (read (Meridian.mem (dx_rapid hf))),
    (vector_rep S.L q).scalar (read (Meridian.mem hf))]
  linear_combination (period:ℂ)*he

end Corner.ModePrimitive
