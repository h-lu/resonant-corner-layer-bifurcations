module
public import Resonant.SlowEnergy.Induction

@[expose] public noncomputable section
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (Block)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : Block v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

lemma suppress (m : ℕ) (C : ℝ) :
    Tendsto (fun h => tenth h * (C * (1+2*Rlog h)^m)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  by_cases hm : m = 0
  · simpa [hm] using root_zero.mul_const C
  have he := ((ShapeCut.small (show (0:ℝ) < (1/10)/m by positivity)).pow m).const_mul C
  rw [zero_pow hm,mul_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with h hp
  change 0 < h at hp
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,div_mul_cancel₀ _ (by positivity),tenth]
  ring

lemma log_bound (m : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h →
      tenth h * (C * (1+|z|)^m) ≤ ε := by
  filter_upwards [self_mem_nhdsWithin,(suppress m C).eventually (ge_mem_nhds hε)]
    with h hp he z hz
  apply le_trans _ he
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hz 1) _) hC.le) (root_pos hp).le

lemma angle (hf : Growing I d F) (ho : IsOpen I) (hr : ρ ∈ I) (k : ℕ) :
    ∃ G, Growing I d G ∧ ∀ z, iteratedDeriv k (fun t => F (ρ,t) z) = fun x => G (ρ,x) z := by
  induction k with
  | zero => exact ⟨F,hf,fun _ => iteratedDeriv_zero⟩
  | succ k ih =>
    obtain ⟨G,hg,he⟩ := ih
    refine ⟨_,hg.angle ho,fun z => ?_⟩
    rw [iteratedDeriv_succ,he]
    exact funext fun x => (hg.dx hr _ _).deriv

lemma term (hf : ShapePeel.Symbolic I F) (ho : IsOpen I) (hr : ρ ∈ I) (k : ℕ)
    (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x,
      tenth h * |iteratedDeriv k (fun t => F (ρ,t) z) x| ≤ ε := by
  obtain ⟨m,hf⟩ := hf
  obtain ⟨G,hg,he⟩ := angle hf ho hr k
  obtain ⟨C,hC,hb⟩ := (hg.mono (Int.self_le_toNat m)).value
    (singleton_subset_iff.mpr hr) isCompact_singleton
  filter_upwards [log_bound m.toNat hC hε,self_mem_nhdsWithin] with h ht hh z hz x
  rw [he]
  exact (mul_le_mul_of_nonneg_left (hb _ (mem_singleton ρ) z x) (root_pos hh).le).trans (ht _ hz)

end Corner.SlowField
