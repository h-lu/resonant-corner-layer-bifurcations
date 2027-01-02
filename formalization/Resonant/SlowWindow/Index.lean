module
public import Resonant.SlowWindow.Uniform

@[expose] public noncomputable section
namespace Corner.SlowWindow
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
open Carrier (Response)
variable {m₀ : ι → ℕ} {p₀ : ℝ} {B₀ : ι → ℝ}
open SlowTrial (degree offset)
open Centers (drift drift_pos energy_eq)
open CubicDecay (Bounded Slow tone osc)
variable {P₀ : PhaseFamily} {A₀ : ι → ℂ}
open SlowDemod (Window)
variable {J₀ : Type} {T : Regime J₀} {F₁ : J₀ → ι}

def width (v : Normal) (c : ℝ) := min c (v.a/4)
def lower (v : Normal) (M : Cylinder) := Real.sqrt (v.a/2)/M.ρ
def upper (v : Normal) (M : Cylinder) := Real.sqrt (2*v.a)/M.ρ

lemma lower_pos (hv : Calibrated v) (hm : ModelSmooth M) : 0 < lower v M := by
  have := hv.a_pos
  have := hm.1
  unfold lower
  positivity

lemma index_le (hh : h ∈ Ioc (0:ℝ) 1) (hn : h*n ≤ b) (σ : Bool) :
    h*modeIndex n σ ≤ 2*b+1 := by
  have he : (modeIndex n σ:ℝ) ≤ 2*(n:ℝ)+1 := by
    exact_mod_cast (show modeIndex n σ ≤ 2*n+1 by unfold modeIndex; split_ifs <;> omega)
  linarith only [hh.2,hn,mul_le_mul_of_nonneg_left he hh.1.le]

lemma momentum (H : SlowDemod.Family v M L ψ c C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n σ, |L h n 0 σ| ≤ width v c →
      NearEnergy v M L c h n 0 ∧ High h n ∧ lower v M ≤ h*n ∧
        h*modeIndex n σ ≤ 2*upper v M+1 := by
  have ha := H.cal.a_pos
  have hm := H.smooth.1
  have hp := lower_pos H.cal H.smooth
  filter_upwards [H.law,Quartic.small_n _ hp,
    Quartic.active (show 0 < v.a/4 by positivity) one_pos (drift_pos v M H.cap)]
    with h he hn hh n σ hi
  have ht : h ∈ Ioc (0:ℝ) 1 := ⟨hh.1.1,hh.2.1⟩
  have hw : NearEnergy v M L c h n 0 := zero_near (hi.trans (min_le_left ..))
  have ha' := Centers.error he H.cap ht hw σ
  rw [energy_eq,Nat.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at ha'
  have hb := abs_le.mp (hi.trans (min_le_right ..))
  have hd := abs_le.mp ha'
  have hz := ht.1
  have hk : 0 ≤ meridianK M h n := by unfold meridianK; positivity
  have hl : lower v M ≤ h*n := by
    rw [lower,div_le_iff₀ hm,mul_right_comm,Real.sqrt_le_iff]
    exact ⟨hk,by change _ ≤ (meridianK M h n)^2; linarith only [hh.2.2,hd.2,hb.1]⟩
  have hu : h*n ≤ upper v M := by
    rw [upper,le_div_iff₀ hm,mul_right_comm]
    apply (Real.le_sqrt hk (by positivity)).mpr
    linarith only [hh.2.2,hd.1,hb.2,ha]
  exact ⟨hw,le_of_not_gt fun he => hl.not_gt (hn n he.le),hl,index_le ht hu σ⟩

lemma label (ho : ∀ n m σ, COrdered v M h m (modeIndex n σ) (L h n m σ))
    (he : COrdered v M h m j a) : ∃ n σ, modeIndex n σ = j ∧ L h n m σ = a := by
  have hp : 0 < j := by
    obtain ⟨_,_,_,_,_,hj,_⟩ := he
    omega
  obtain ⟨n,σ,hn⟩ := Azimuth.occurrence (j-1)
  rw [Nat.sub_add_cancel hp] at hn
  refine ⟨n,σ,hn,Azimuth.unique ?_ he⟩
  rw [← hn]
  exact ho ..

end Corner.SlowWindow
