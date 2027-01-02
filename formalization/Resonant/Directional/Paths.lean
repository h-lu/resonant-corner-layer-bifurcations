module
public import Resonant.Directional.Complete
public import Resonant.Mixed.Time

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}


def times (R : Regime ι) (p : ℝ) := fun i => timeBox (R.h i) p
abbrev during (R : Regime ι) (p : ℝ) := across R (times R p)

lemma times_compact (R : Regime ι) (p : ℝ) : ∀ᶠ i in R.l, IsCompact (times R p i) :=
  Eventually.of_forall fun _ => isCompact_Icc

lemma times_small (R : Regime ι) (hp : 0 < p) : Tendsto Prod.snd (during R p).l (𝓝 (0:ℝ)) := by
  refine squeeze_zero_norm' ?_ ((R.rpow hp).comp (range_fst R (times R p)))
  exact over_iff.mpr (Eventually.of_forall fun _ _ hx => abs_le.mpr hx)

abbrev Tame {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (R : Regime ι) (p : ℝ)
    (n : ℕ) (g : ι → ℝ → ℝ → Y) := Jets R (times R p) id n (fun i a _ => g i a)

lemma tame_fixed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : ℝ) (n : ℕ) {g : ι → Y} (h : Cost R false g) : Tame R p n (fun i _ _ => g i) := by
  refine Jets.fixed (One.static (times_compact R p) (Eventually.of_forall fun _ => continuousOn_const)
    (v := fun i _ => g i) ?_) id n
  exact RankOne.pull (u := g) h (range_fst R _) (fun _ => rfl)

lemma tame_clock (R : Regime ι) (hp : 0 < p) (n : ℕ) :
    Tame R p n (fun i _ => timeH (R.h i)) := by
  have ht := times_small R hp
  refine ⟨Eventually.of_forall fun i => Eventually.of_forall fun _ _ _ =>
    (time_smooth _).contDiffAt,fun k _ => ?_⟩
  have h := Mixed.Run.clock (R := during R p) ht k
  refine One.static (times_compact R p) ?_ (h.level k le_rfl)
  refine Eventually.of_forall fun i x _ => ?_
  have he := (time_smooth (R.h i)).contDiffAt (x := x)
  simp only [id_eq,iteratedDeriv_eq_iteratedFDeriv]
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)).continuous.continuousAt.comp
    (he.continuousAt_iteratedFDeriv (k := k) (by simp))).continuousWithinAt

lemma inv_time (R : Regime ι) (hp : 0 < p) (n : ℕ) :
    Tame R p n (fun i _ t => ((timeH (R.h i) t)^2)⁻¹) := by
  simp only [← inv_pow]
  have h := times_small R hp
  exact ((tame_clock R hp n).inv ((move (R := during R p) h).pos.mono fun _ hi => hi.ne')
    (from_move h (Isolate.inv (move (R := during R p) h)))).pow 2

structure Paths (B : Base N) (R : Regime ι) (L A₀ T p : ℝ) (f : ι → RealPath N) : Prop where
  power : 0 < p
  rect : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), RealRectangle B.d.Ω (R.h i) L A₀ T p (f i) a
  bounds : ∀ k, ∃ C > (0:ℝ), ∀ᶠ i in R.l, RealJetBounds B.d.Ω (R.h i) T p (f i) k (C * R.h i^(-C))

namespace Paths
variable (s : Paths B R L A₀ T p f)
include s

lemma slices : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ times R p i,
    Slice B ((f i).data a) ((f i).ref a) ((f i).graph a) (R.h i) L T t :=
  (R.pos.and s.rect).mono fun _ hi => hi.2.mono fun _ ha _ ht => slice ha hi.1 ht

lemma eigen (n : ℕ) : Tame R p n (fun i a => ((f i).graph a).b) := by
  refine of_jets (times_compact R p)
    (s.slices.mono fun _ hi => hi.mono fun _ ha _ ht => (ha _ ht).frame.1) fun k => ?_
  obtain ⟨C,hc,hk⟩ := s.bounds k
  exact ⟨C,hc,hk.mono fun _ hi => hi.2.2.1⟩

lemma vector (n : ℕ) : Tame R p n (fun i a => vecD B ((f i).graph a)) := by
  refine field_jets (times_compact R p)
    (s.slices.mono fun _ hi => hi.mono fun _ ha _ ht => (ha _ ht).vector_joint) fun k => ?_
  obtain ⟨C,hc,hk⟩ := s.bounds k
  exact ⟨C,hc,hk.mono fun _ hi => hi.2.2.2.1⟩

lemma error (n : ℕ) : Tame R p n (fun i a => errD B ((f i).data a) ((f i).ref a) (R.h i)) := by
  refine field_jets (P := fun i a t => residual ((f i).data a) ((f i).ref a) (timeH (R.h i) t))
    (times_compact R p)
    (s.slices.mono fun _ hi => hi.mono fun _ ha _ ht => (ha _ ht).error) fun k => ?_
  obtain ⟨C,hc,hk⟩ := s.bounds k
  exact ⟨C,hc,hk.mono fun _ hi => hi.2.1⟩

lemma potential (n : ℕ) : Tame R p n (fun i a => potD B ((f i).data a) ((f i).ref a) (R.h i)) := by
  have h : Tame R p n (fun i a =>
      sectionAt B (fun t => Z ((f i).data a) ((f i).ref a) (timeH (R.h i) t))) := by
    refine field_jets (P := fun i a t => Z ((f i).data a) ((f i).ref a) (timeH (R.h i) t))
      (times_compact R p)
      (s.slices.mono fun _ hi => hi.mono fun _ ha _ ht => (ha _ ht).potential) fun k => ?_
    obtain ⟨C,hc,hk⟩ := s.bounds k
    exact ⟨C,hc,hk.mono fun _ hi => hi.1⟩
  exact h.smul (inv_time R s.power n)
end Paths
end Corner.Directional
