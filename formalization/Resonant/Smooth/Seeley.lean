module
public import Resonant.Smooth.Side

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
open Blocks
namespace Face
variable {H : Face A} {f : A → ℝ} {x : A}


variable [FiniteDimensional ℝ A]

lemma first_cont (k : ℕ) (hf : ContDiffOn ℝ ∞ f H.above) (hc : HasCompactSupport f) :
    Continuous (H.first k f) := by
  rw [continuous_clm_apply]
  intro v
  exact ((ext_cont (dir_smooth hf (H.hor v)).continuousOn (H.dir_compact hc _) k).add
    (ext_cont (dir_smooth hf (H.vert v)).continuousOn (H.dir_compact hc _) (k+1))).congr
      fun y => (first_apply k hf hc y v).symm

lemma has (k : ℕ) (hf : ContDiffOn ℝ ∞ f H.above) (hc : HasCompactSupport f) (x : A) :
    HasFDerivAt (H.extend k f) (H.first k f x) x := by
  rcases lt_trichotomy (H.L x) 0 with hn|hz|hp
  · exact (first_neg k hf hc hn).1
  · have h₁ := first_above k hf (show x ∈ H.above from hz.ge)
    have h₂ := up_to_closure H.neg_open H.neg_convex (ext_cont hf.continuousOn hc k).continuousOn
      (fun _ hx => (first_neg k hf hc hx).1) (first_cont k hf hc).continuousOn
    rw [H.cl_neg] at h₂
    have h := h₁.union (h₂ x hz.le)
    rwa [H.cover,hasFDerivWithinAt_univ] at h
  · exact (first_above k hf (show x ∈ H.above from hp.le)).hasFDerivAt
      (mem_of_superset (H.pos_open.mem_nhds (show x ∈ H.pos from hp))
        fun _ hx => le_of_lt (show 0 < H.L _ from hx))

theorem smooth (hf : ContDiffOn ℝ ∞ f H.above) (hc : HasCompactSupport f) (k) :
    ContDiff ℝ ∞ (H.extend k f) := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing f k with
  | zero => simpa using ext_cont hf.continuousOn hc k
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,contDiff_clm_apply_iff]
    refine ⟨fun x => (has k hf hc x).differentiableAt,by simp,fun v => ?_⟩
    have he : (fun x => fderiv ℝ (H.extend k f) x v) =
        H.extend k (H.dir f (H.hor v)) + H.extend (k+1) (H.dir f (H.vert v)) :=
      funext fun y => by rw [(has k hf hc y).fderiv]; exact first_apply k hf hc _ _
    rw [he]
    exact (ih (dir_smooth hf _) (H.dir_compact hc _) _).add
      (ih (dir_smooth hf _) (H.dir_compact hc _) _)

lemma local_extension (h : ∀ᶠ y in 𝓝 x, y ∈ H.above → ContDiffWithinAt ℝ ∞ f H.above y) :
    ∃ g, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ y in 𝓝 x, y ∈ H.above → g y = f y := by
  obtain ⟨b,hb,hc,hs,_,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) (show
    {y | y ∈ H.above → ContDiffWithinAt ℝ ∞ f H.above y} ∈ 𝓝 x from h)
  have hs' : ContDiff ℝ ∞ b := hs
  have hm : ContDiffOn ℝ ∞ (b*f) H.above := by
    intro y hy
    by_cases h : y ∈ tsupport b
    · exact hs'.contDiffAt.contDiffWithinAt.mul (hb h hy)
    · apply ContDiffAt.contDiffWithinAt
      refine (show ContDiffAt ℝ ∞ (0:A → ℝ) y from contDiffAt_const).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      simp [hz]
  have hn : ∀ᶠ y in 𝓝 x, b y ≠ 0 := hs'.continuous.continuousAt.eventually_ne (by rw [hx]; norm_num)
  refine ⟨fun y => H.extend 0 (b*f) y / b y,hn.mono fun _ hy =>
    (smooth hm hc.mul_right 0).contDiffAt.div hs'.contDiffAt hy,hn.mono fun y hy h => ?_⟩
  change H.extend 0 (b*f) y / b y = f y
  rw [ext_above _ _ h,Pi.mul_apply,mul_div_cancel_left₀ _ hy]

end Face

end Corner.Up

