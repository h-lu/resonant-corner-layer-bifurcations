module
public import Resonant.Roam.Profile
public import Resonant.Mobile.Sheet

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


structure Sheet (v : Normal) (S : Set (Data N)) (R : Refs N) where
  book : Mobile.Sheet v S R

def Picks (l : Filter ι) (S : Set (Data N)) (P : ι → Data N) (Λ : ι → Set (E N)) :=
  ∀ᶠ i in l, P i ∈ S ∧ Label (P i) (Λ i)

def seqR (R : Refs N) (P : ι → Data N) (Λ : ι → Set (E N)) (h : ι → ℝ) :=
  fun i => R (P i) (Λ i) (h i)
def resR (R : Refs N) (P : ι → Data N) (Λ : ι → Set (E N)) (h : ι → ℝ) :=
  fun i => residual (P i) (R (P i) (Λ i)) (h i)
def diffR (R : Refs N) (P : ι → Data N) (Λ : ι → Set (E N)) (A : ι → Field N)
    (h : ι → ℝ) := fun i => A i - seqR R P Λ h i

variable (J : Sheet v S R)
include J

lemma Sheet.geom (hd : d ∈ S) : Geometry d := J.book.smooth.1 _ hd

lemma Sheet.stream (hp : Picks l S P Λ) : Stream l P :=
  ⟨S,J.book.smooth,hp.mono fun _ hi => hi.1⟩

lemma Sheet.smooth : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
    ClassicalField d (R d D t) ∧ Smooth d.closed (R d D t) := by
  filter_upwards [J.book.regular] with t ht d hd D hD
  have hr := (ht _ hd _ hD).1
  have hs : Smooth d.closed (R d D t) := fun x hx =>
    (hr.2 _ hx).comp (f := fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨⟨fun _ hx => (hs _ hx).of_le (by simp),hr.1⟩,hs⟩

lemma Sheet.weights : ∃ m > 0, ∃ C > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D,
    Label d D → ∀ x ∈ d.closed, m * weight d t x - C ≤ Z d (R d D) t x ∧
      |Z d (R d D) t x| ≤ C * weight d t x := by
  obtain ⟨m,hm,C,hC,hb⟩ := J.book.weights
  refine ⟨m,hm,C,hC,?_⟩
  filter_upwards [hb] with t ht d hd D hD x hx
  have h := ht _ hd _ hD x hx
  have he := (h.2 0 (by decide)).1
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at he
  exact ⟨h.1,he⟩

lemma Sheet.res_smooth : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → Smooth d.closed (residual d (R d D) t) := by
  obtain ⟨_,_,_,hb⟩ := J.book.bounds
  obtain ⟨_,_,hC⟩ := hb.2.1 0 0 1 zero_lt_one
  filter_upwards [hC] with t ht d hd D hD x hx
  have hh := (ht d hd D hD x hx).1 x hx
  simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] using! hh

lemma Sheet.res_bound (j : ℕ) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ x ∈ d.closed,
      ‖iteratedFDeriv ℝ j (residual d (R d D) t) x‖ ≤ t^K := by
  obtain ⟨_,_,_,hb⟩ := J.book.bounds
  obtain ⟨C,_,hC⟩ := hb.2.1 0 j (|K|+1) (by positivity)
  filter_upwards [hC,absorb C K] with t ht he d hd D hD x hx
  have hh := (ht d hd D hD x hx).2.1
  exact le_trans (by simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] using! hh) he

lemma Sheet.res_value (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → SupLE d (residual d (R d D) t) (t^K) := by
  filter_upwards [J.res_bound 0 K] with t ht d hd D hD x hx
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using ht d hd D hD x hx

lemma Sheet.res_small (hP : Picks l S P Λ) (hh : Tendsto h l (𝓝[>] 0))
    (K : ℝ) (hc : ∀ᶠ i in l, |c i| ≤ (h i ^ K)⁻¹) :
    SmallJets l P c (resR R P Λ h) := by
  refine ⟨?_,fun n ε he => ?_⟩
  · filter_upwards [hP,hh.eventually J.res_smooth] with i hp hs using hs _ hp.1 _ hp.2
  filter_upwards [hc,hh.eventually (J.res_bound n (K+1)),hP,
    hh.eventually eventually_mem_nhdsWithin,(hh.mono_right nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds he)] with i hi hb hPi hp ht x hx
  have h0 : 0 < h i := hp
  refine le_trans (mul_le_mul hi (hb _ hPi.1 _ hPi.2 x hx) (norm_nonneg _) (by positivity)) ?_
  rw [Real.rpow_add_one h0.ne',inv_mul_cancel_left₀ (by positivity)]
  exact le_of_lt ht

end Corner.Roam
