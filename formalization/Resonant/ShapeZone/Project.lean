module
public import Resonant.ShapeZone.Guard

@[expose] public noncomputable section
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (Ready)
variable {B : Block v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}

def pr (B : Block v P) (S : Scale) (A : ℝ) (n m : ℕ) (f : Wave) (p : Plane) :=
  ContourJets.project (B.op S m p) (mid v n m p) (rad A p) (rep f)

def orbit (f : ι → Wave) (i : ι) (y : Hub) : Meridian.H := Orbit.action y.2 (rep (f i))

def projected (B : Block v P) (S : Scale) (A : ℝ) (d : ι → ℝ) (R : Regime ι)
    (N M : ι → ℕ) (f : ι → Wave) (i : ι) (y : Hub) :=
  Orbit.action y.2 (pr B S A (N i) (M i) (f i) (shift d R i y))

lemma orbit_smooth (hf : ∀ i, rapidWave (f i)) (i : ι) : ContDiff ℝ ∞ (orbit f i) :=
  (Orbit.smooth_action (hf i)).comp contDiff_snd

lemma open_rim (J : B.Interval ε) (hq : q ∈ B.box ε)
    (H : Rim (B.levels q.1) q.2 n m (mid v n m q) (rad A q)) :
    ∀ᶠ p in 𝓝 q, Rim (B.levels p.1) p.2 n m (mid v n m p) (rad A p) := by
  have hc (k : ℕ) (s : Bool) : ContinuousAt (fun p : Plane => B.levels p.1 p.2 k m s) q :=
    (J.lip k m s).continuousOn.continuousAt ((B.isOpen_box ε).mem_nhds hq)
  have ha : ContinuousAt (mid v n m) q := (mid_smooth ..).continuous.continuousAt
  have hr : ContinuousAt (rad A) q := (rad_smooth ..).continuous.continuousAt
  have hb (s : Bool) : ∀ᶠ p in 𝓝 q, |B.levels p.1 p.2 n m s - mid v n m p| < rad A p :=
    ((hc n s).sub ha).abs.eventually_lt hr (H.both s)
  filter_upwards [(hc (n-1) true).eventually_lt (ha.sub hr) H.prev,
    (ha.add hr).eventually_lt (hc (n+1) false) H.next,hb false,hb true] with p ht hu hf hg
  exact ⟨ht,hu,by rintro (_|_) <;> assumption⟩

namespace Zone
variable (Z : Zone v K γ d R N M) (H : Ready B K S γ C ε)
include Z H

lemma identify (f : ι → Wave) :
    ∀ᶠ i in R.l, ∀ᶠ y in 𝓝 (0:Hub),
      projected B S (coefficient S γ C) d R N M f i y =
        ContourJets.project (moved B S d R M i y) (centers v d R N M i y)
          (radii (coefficient S γ C) d R i y) (orbit f i y) := by
  filter_upwards [(Z.guard H).good,ShapeBox.regular (Z.inside H) S M,Z.box H]
    with i hi hr hb
  have hc := (centers_smooth v d R N M i).contDiffAt (x := 0)
  have hw := (radii_smooth (coefficient S γ C) d R i).contDiffAt (x := 0)
  have hm := PairOrbit.Clear.near hi hr.self_of_nhds hc hw
  have ht := (ShapeBox.shift_smooth d R i).contDiffAt (x := 0)
  have hp : B.OpenAt (shift d R i 0).1 (shift d R i 0).2 := by
    rw [shift_zero]; exact H.interval.at_point hb
  have hg := (hp.smooth S (M i)).comp (0:Hub) ht
  have hs := ht.continuousAt.eventually hp
  have hj : PairOrbit.Clear (B.op S (M i) (shift d R i 0)) (centers v d R N M i 0)
      (radii (coefficient S γ C) d R i 0) := by
    have hv := hp.self_of_nhds.toValid
    rw [shift_zero] at hv ⊢
    rw [ShapeBox.moved_zero hv S] at hi
    exact hi
  have ha := PairOrbit.Clear.near (G := B.op S (M i) ∘ shift d R i) (x := 0)
    (c := centers v d R N M i) (d := radii (coefficient S γ C) d R i) hj hg hc hw
  filter_upwards [hs,ha,hm] with y hy h₀ h₁
  exact PairOrbit.action_project hy.toValid h₀ h₁ _

theorem projected_path (hf : ∀ i, rapidWave (f i))
    (hu : Path R (fun _ => (0:Hub)) false n (orbit f)) :
    Path R (fun _ => (0:Hub)) false n (projected B S (coefficient S γ C) d R N M f) := by
  refine (ContourJets.controlled (ShapeBox.rotation (Z.inside H) H.ground.potential Z.cost_m n)
    (Z.centers_path H n) (Z.radii_path H _ n) hu (Z.guard H) ?_).congr (Z.identify H f)
  filter_upwards [ShapeBox.regular (Z.inside H) S M] with i hi
  exact ⟨hi,Eventually.of_forall fun _ => (centers_smooth ..).contDiffAt,
    Eventually.of_forall fun _ => (radii_smooth ..).contDiffAt,
    Eventually.of_forall fun _ => (orbit_smooth hf i).contDiffAt⟩
end Zone

end Corner.ShapeZone
