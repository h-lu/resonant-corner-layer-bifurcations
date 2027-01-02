module
public import Resonant.SlowSource.Radial

@[expose] public noncomputable section
namespace Corner.SlowMass
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}
open SlowEnergy (angle size speed root_pos size_nn wave_le vertical)
open SlowEnergy renaming root → tenth
open Orbit
variable {φ : Orbit.Plane → ℂ}
open Away (Regime)
variable {ι : Type} {R : Regime ι} {X Y Z : ι → ℝ} {d e₁ e₂ : ℤ} {U V W : ι → Wave} {N : ι → ℕ}
open SlowSup GroundSlice SmallBand
open GroundBand (margin margin_pos)
open SlowEnergy (Thin price price_nn)
open SlowProject
open Carrier (Radial Circular forcingLine)
variable {F₀ G₀ : Line} {a₀ a₁ : ℝ → ℂ} {D₀ D₁ : ι → ℝ → ℂ} {P Q : ι → Wave}
open SlowSource

lemma self (hu : rapidWave u) : bracket u u = (waveNorm u:ℂ)^2 := by
  have hr := read (Meridian.mem hu)
  rw [hr.bracket_eq hr,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,hr.norm_sq,Complex.ofReal_mul,Complex.ofReal_pow,
    mul_div_cancel_left₀ _ period_ne]

lemma pure_pair (S : Scale) (a b : ℝ → ℂ) :
    bracket (pureWave S a) (pureWave S b) = Carrier.pair a b := by
  rw [pureWave,pureWave,Carrier.separated,S.L.normal,ite_eq_left rfl,Complex.ofReal_one,one_mul]

lemma mass_eq (S : Scale) (ha : Circular a₀) :
    Carrier.pair a₀ a₀ = (waveNorm (pureWave S a₀):ℂ)^2 :=
  (pure_pair S a₀ a₀).symm.trans (self (GroundSlice.rapid S ha))

def dual (M : Cylinder) := (Carrier.weight M)⁻¹

lemma weight_ne (hm : ModelSmooth M) (x : ℝ) : Carrier.weight M x ≠ 0 := by
  obtain ⟨_,hd⟩ := (Strip.valid hm).exists
  have hp := div_pos (sq_pos_of_pos (hd.pos x)) (hd.zero_pos x)
  exact Complex.ofReal_ne_zero.mpr hp.ne'

lemma dual_ok (hm : ModelSmooth M) : Circular (dual M) :=
  ⟨(Carrier.nzero hm).smooth.inv (weight_ne hm),(Carrier.nzero hm).per.comp Inv.inv⟩

lemma duality (hm : ModelSmooth M) (a : ℝ → ℂ) :
    Carrier.pair (dual M) (coefficient false M a) = Carrier.pair a a := by
  apply congrArg Carrier.average
  funext x
  have hk : star (Carrier.weight M x) = Carrier.weight M x := Complex.conj_ofReal _
  simp only [dual,Pi.inv_apply,star_inv₀,hk,coefficient,Bool.false_eq_true,
    ↓reduceIte,Pi.mul_apply,Pi.star_apply]
  field_simp [weight_ne hm x]

def density (M : Cylinder) (a : ℝ → ℂ) :=
  avg (fun x => ‖coefficient false M a x‖^2)

lemma shared (σ : Bool) (M : Cylinder) (a : ℝ → ℂ) :
    Carrier.pair (coefficient σ M a) (coefficient σ M a) = (density M a:ℂ) := by
  unfold density
  apply Carrier.self
  intro x
  cases σ <;> simp [coefficient]

lemma density_eq (S : Scale) (hm : ModelSmooth M) (ha : Circular a₀) :
    density M a₀ = waveNorm (pureWave S (coefficient false M a₀)) ^ 2 := by
  apply Complex.ofReal_injective
  rw [← shared false,Complex.ofReal_pow]
  exact mass_eq S ((ha.mul ha.conj).mul (Carrier.nzero hm))

end Corner.SlowMass
