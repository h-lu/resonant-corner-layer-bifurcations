module
public import Resonant.SpinForm.Change

@[expose] public noncomputable section
namespace Corner.SpinForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian Strip
open ModeCut (normE normE_sq)
open ModeProduct (solve moment)
open PoleSource (Pair Sources)
open PoleForm (Coercive cost cost_pos Difference)
open PoleInverse (Solution)
open Quartic (Gap Allowed)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {S : Scale} {u w : graph S.A} {f g : Wave} {Q : Op S}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
open SlowSource (rhs partner)
open PoleGap (degree)
open SpinCenter (Values)
variable {ξ ζ : Wave}
open SpinMoment (lag Stable)
open ShapeStrip (Block)
open Rayleigh (energy)
open PoleSource (Control)
open SpinCenter (band)
variable {P : Revolution} {G : Block v P} {x y z s : ℝ}

lemma limit (hv : Calibrated v) (he : |Centers.energy v M n m h| < 1) (τ : Bool) :
    (h*(degree τ m))^2 ≤ 4*(1+v.a) := by
  rw [Centers.energy_eq] at he
  cases τ
  · simp only [degree,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,mul_zero]
    nlinarith [hv.a_pos]
  simp only [degree,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [(abs_lt.mp he).2,sq_nonneg (meridianK M h n)]

lemma stable (hs : S.L.potential = v.lower) (hx : x ∈ interior G.K) (hv : Calibrated v)
    (ht : (G.Y x).toroidal = true) (hw : Waves v (G.Y x) L ψ)
    (hd : SeparateDegrees v (G.Y x)) (H : Hit R L N D) (E : Anchor R L N D W) (ha : 0 < A) :
    ∀ᶠ i in R.l, SpinMoment.Stable S v (G.Y x) (D i) (R.h i) (W i) (lag (R.h i) (W i))
      A (price (4*(1+v.a))) := by
  have hm := G.smooth (G.inside (interior_subset hx))
  filter_upwards [H.active,H.selected hv hm ht hw hd (le_refl 10),E.center,E.local_mem,
    E.down.eventually (CenterRank.selected hv hm hw (fun _ => hd)),SpinCenter.across (R := R) (patch hs hx),
    SpinCenter.reach ht hw H one_pos,R.down.eventually (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))]
    with i hi he hc hu hc' hp hk hh
  have hl := CenterBlocks.allowed he hi.1
  have hr := CenterBlocks.allowed (hc' (N i) (D i) ⟨.inl ht,hc.1,hc.2.2⟩) hi.1
  have hm' := SpinCenter.inside (R.h i)
  have ht' := SpinCenter.small (show R.h i ∈ Ioo (0:ℝ) (1/2) from ⟨hh.1,by linarith [hh.2]⟩) hu
  refine ⟨hs,⟨by linarith [hh.2],by linarith [hh.2,ht'.2],(ratios hh hu).1⟩,
    ⟨ha,by unfold price; linarith [hv.a_pos]⟩,hl,hr,(hp _ hm').coercive,(hp _ hu).coercive,?_⟩
  exact fun τ => form hl.valid hr.valid hh hu hp (limit hv (hk _ hm') τ)

end Corner.SpinForm
