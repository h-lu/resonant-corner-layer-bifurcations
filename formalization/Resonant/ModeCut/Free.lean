module
public import Resonant.ModeCut.Split

@[expose] public noncomputable section
namespace Corner.ModeCut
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

def free (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) :=
  plus S (central S M h) ((h*m)^2)

def value (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) (q : Meridian.Index) :=
  symbol S M h q + (h*m)^2

lemma symmetric (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) :
    Strip.Symmetric (free S M h m) :=
  symm_plus (symmetric_central S M h) _

lemma operator_eq (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) (u w : graph S.A) :
    ⟪u,operator S M h m w⟫_ℂ = ⟪u,free S M h m w⟫_ℂ + ⟪u,Strip.patch S M h w⟫_ℂ := by
  rw [operator,free,plus_pair,plus_pair,add_apply,inner_add_right,add_right_comm]

lemma sum (M : Cylinder) (h : ℝ) (m : ℕ) (u : graph S.A) :
    HasSum (fun q => value S M h m q * amount S u q) (energy (free S M h m) u) := by
  rw [free,Rayleigh.energy_add]
  simpa only [value,add_mul] using
    (Rungs.series S M h u).add ((mass_sum S u).mul_left ((h*m)^2))

lemma amount_add (hu : u ∈ band S I) (hw : w ∈ band S K) (hd : Disjoint I K)
    (q : Meridian.Index) : amount S (u+w) q = amount S u q + amount S w q := by
  change ‖coeff (u+w) q‖^2 / period = ‖coeff u q‖^2 / period + ‖coeff w q‖^2 / period
  rw [coeff_add]
  by_cases hq : q ∈ I
  · simp [off hw (Set.disjoint_left.mp hd hq)]
  simp [off hu hq]

lemma energy_add (hu : u ∈ band S I) (hw : w ∈ band S K) (hd : Disjoint I K)
    (M : Cylinder) (h : ℝ) (m : ℕ) :
    energy (free S M h m) (u+w) = energy (free S M h m) u + energy (free S M h m) w := by
  apply (sum M h m (u+w)).unique
  simpa only [amount_add hu hw hd,mul_add] using (sum M h m u).add (sum M h m w)

lemma cross_re (hu : u ∈ band S I) (hw : w ∈ band S K) (hd : Disjoint I K)
    (M : Cylinder) (h : ℝ) (m : ℕ) : (⟪u,free S M h m w⟫_ℂ).re = 0 := by
  have he := energy_add hw hu hd.symm M h m
  rw [GroundBand.expand (symmetric S M h m),GroundBand.cross] at he
  linarith only [he]

lemma cross (hu : u ∈ band S I) (hw : w ∈ band S K) (hd : Disjoint I K)
    (M : Cylinder) (h : ℝ) (m : ℕ) : ⟪u,free S M h m w⟫_ℂ = 0 := by
  apply Complex.ext (cross_re hu hw hd M h m)
  have he := cross_re hu ((band S K).smul_mem Complex.I hw) hd M h m
  simpa [inner_smul_right] using he

lemma orthogonal (hu : u ∈ band S I) (hw : w ∈ band S K) (hd : Disjoint I K) :
    ⟪J S.A u,J S.A w⟫_ℂ = 0 := by
  refine extend hu (P := fun x => ⟪J S.A x,J S.A w⟫_ℂ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (fun x hx => ?_)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p,hp,rfl⟩ := hx
    rw [J_mode]
    exact off hw (Set.disjoint_left.mp hd hp)
  | zero => rw [map_zero,inner_zero_left]
  | add x y _ _ hx hy => rw [map_add,inner_add_left,hx,hy,add_zero]
  | smul a x _ hx => rw [map_smul,inner_smul_left,hx,mul_zero]

end Corner.ModeCut
