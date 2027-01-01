module
public import Resonant.Roam.Wall

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}

open RefBuild
variable {χ : Line} {β : ℝ} {z ν : E N}

lemma Sheet.ref_outer (J : Sheet v S R) : ∃ C > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
    ∀ x ∈ d.closed \ d.strip, |R d D t x - d.m x| ≤ C*t := by
  rcases S.eq_empty_or_nonempty with he|⟨d₀,h₀⟩
  · exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ hp => (he ▸ hp : _ ∈ (∅ : Set (Data N))).elim⟩
  obtain ⟨_,χ,β,hb⟩ := J.book.bounds
  have hc := (hb.1.2.1 _ h₀ ∅ ⟨empty_subset _,fun _ hx => False.elim hx⟩).2.2.2.1
  obtain ⟨A,hA,ha⟩ := wall_bound J.book.smooth hc
  obtain ⟨B,hB,hw⟩ := hb.2.2.2.2.2.2.2.1 0
  obtain ⟨C,hC,hf⟩ := hb.2.2.2.2.2.2.2.2 0
  refine ⟨max (B+A) C,by positivity,?_⟩
  filter_upwards [hw,hf,Ioo_mem_nhdsGT one_pos] with t hw hf ht d hp D hD x hx
  have hh : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  rcases le_or_gt β (bdryDist d x) with hi|hi
  · have hf' := (hf _ hp D hD _ hx hi).1
    simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at hf'
    exact (hf'.trans (remainder_small hC hh (d.q x))).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) ht.1.le)
  obtain ⟨z,hz,ν,hn,he⟩ := LogBounds.wall_cover (J.geom hp) hx.1
  have hs : bdryDist d x ∈ Ico 0 β := ⟨infDist_nonneg,hi⟩
  have hw' := (hw _ hp D hD _ hz _ hn _ hs).1
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,← he] at hw'
  have h₁ := hw'.trans (remainder_small hB hh (d.q x))
  have h₂ := ha _ hp _ hz _ hn _ hs _ hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) ht.1.le)
  rw [add_mul]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

lemma Sheet.outer_bound (J : Sheet v S R) (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ u, SupLE d (u - R d D t) (t^(1+ρ)) →
      ∀ x ∈ d.closed \ d.strip, |u x-d.m x| ≤ |d.q x| / 2 := by
  obtain ⟨C,hC,hq⟩ := outside_gap J.book.smooth
  obtain ⟨A,hA,ha⟩ := J.ref_outer
  have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hl := hh.const_mul A
  rw [mul_zero] at hl
  filter_upwards [ha,hl.eventually (Iio_mem_nhds (show 0 < C/4 by positivity)),
    (small_power hh (show 0 < 1+ρ by positivity)).eventually
      (Iio_mem_nhds (show 0 < C/4 by positivity))] with t ht hm he d hp D hD u hu x hx
  have hl : |u x-R d D t x| ≤ C/4 := (hu x hx.1).trans (le_of_lt he)
  have hb := (ht d hp D hD x hx).trans (le_of_lt hm)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hl,abs_le.mp hb,hq _ hp x hx]

end Corner.Roam
