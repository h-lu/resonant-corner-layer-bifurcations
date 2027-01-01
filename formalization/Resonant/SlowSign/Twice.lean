module
public import Resonant.SlowTrial.Limit

@[expose] public noncomputable section
namespace Corner.SlowSign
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

theorem twice_gap (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) :
    ∃ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m, |SlowSpan.center v h m| ≤ h/2 →
      ∀ a e, CMode v M h (2*m) a e → δ ≤ |a| := by
  obtain ⟨c,hc,C,hC,ε,hε,p,_,he,_⟩ := hw.2.2
  have ha := hv.a_pos
  have hd := drift_pos v M hC
  refine ⟨min c v.a,lt_min hc ha,?_⟩
  filter_upwards [Azimuth.exact_levels hv hm hw.1,
    Quartic.active ha hε (show 0 < 2 + drift v M C by positivity)] with h hx hh m hb a e hu
  obtain ⟨n,σ,rfl⟩ := hx.covers _ _ _ hu
  by_contra! hz
  have hn : NearEnergy v M L c h n (2*m) :=
    ⟨.inl ht,.inr ⟨σ,hz.le.trans (min_le_left ..)⟩⟩
  have hk := Centers.error (he _ hh.1).1 hC ⟨hh.1.1,hh.2.1⟩ hn σ
  rw [energy_eq] at hk
  push_cast at hk
  unfold SlowSpan.center at hb
  linarith only [(abs_lt.mp (hz.trans_le (min_le_right ..))).2,
    (abs_le.mp hk).1,(abs_le.mp hb).1,sq_nonneg (meridianK M h n),hh.2.2,ha]

theorem twice (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hc : ∀ᶠ i in R.l, |SlowSpan.center v (R.h i) (N i)| ≤ R.h i/2)
    (hf : Controlled R d U)
    (hi : ∀ᶠ i in R.l, CInverse v M (R.h i) (2*N i) (U i) (W i)) :
    Controlled R d W := by
  obtain ⟨δ,hδ,he⟩ := twice_gap hv hm ht hw
  obtain ⟨S,hs⟩ := Meridian.scale hv.lower
  refine ⟨hi.mono fun _ hh => hh.1,(hf.norm.scale (inv_nonneg.mpr hδ.le)).mono
    (fun _ => wave_nonneg _) ?_⟩
  filter_upwards [R.down.eventually he,R.down.eventually (Strip.valid hm),
    hc,hf.rapid,hi] with i ha hd hh hr hu
  rw [le_inv_mul_iff₀ hδ]
  exact norm_gap ((hd.bound S).data hs _) (Orbit.regular _ _) hr ⟨hu.1,hu.2.1⟩
    (fun a e hm => .inl (ha _ hh a e hm))

end Corner.SlowSign
