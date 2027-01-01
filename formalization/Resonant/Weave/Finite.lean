module
public import Resonant.Weave.Choose

@[expose] public noncomputable section
namespace Corner.Weave
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q : Field N} {ι κ X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]

open Gauge OuterPath Lens Finset
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {θ : Line} {α : ℕ → ℝ} {Y Z : ℕ → Piece N} {a h : ℝ}
variable {n l : ℕ}


def atH (h : ℝ) (f : Piece N) := fun a D => f a D h

def block (Y : ℕ → Piece N) (θ : Line) (α : ℕ → ℝ) (k : ℕ) :=
  Y 0 + ∑ i ∈ Finset.range k, term Y θ i (α i)

def full (Y : ℕ → Piece N) (θ : Line) (α : ℕ → ℝ) : Piece N :=
  fun a D h x => Y 0 a D h x + ∑' i, term Y θ i (α i) a D h x

lemma view_eq (p : Probe M) (he : ∀ᶠ h in 𝓝 p.h, atH h f = atH h g) :
    p.view L f =ᶠ[𝓝 0] p.view L g := by
  have ht : Tendsto (fun z : Lens.Box N => p.h*Real.exp z.1) (𝓝 0) (𝓝 p.h) := by
    simpa using (show ContinuousAt (fun z : Lens.Box N => p.h*Real.exp z.1) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually he] with z hz
  exact congrFun (congrFun (congrFun hz _) _) _

namespace Chosen
variable (H : Chosen M Y θ α)
include H

lemma term_cost (i : ℕ) :
    Cost (id : Probe M → Probe M) expo (i+2) (term Y θ i (α i)) :=
  gated (H.series i).2.2 H.cut (fun _ => α i) (fun _ => (H.limit i).1)

lemma block_cost (k : ℕ) :
    Cost (id : Probe M → Probe M) expo 0 (block Y θ α k) :=
  (H.series 0).1.add (Cost.sum fun i _ => (H.term_cost i).lower (by positivity))

lemma local_fin (hh : 0 < h) : ∀ᶠ m in atTop, ∀ᶠ t in 𝓝 h,
    atH t (full Y θ α) = atH t (block Y θ α m) := by
  have hu : Tendsto α atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (H.limit n).1.le) (fun n => (H.limit n).2.le)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds (half_pos hh)))
  filter_upwards [eventually_ge_atTop k] with m hm
  filter_upwards [lt_mem_nhds (half_lt_self hh)] with t ht
  funext a D x
  simp only [full,block,atH,Pi.add_apply,Finset.sum_apply]
  rw [tsum_eq_sum (s := Finset.range m)]
  intro i hi
  have ha : α i < t := lt_trans (hk i (hm.trans (not_lt.mp (mt Finset.mem_range.mpr hi)))) ht
  have he := cut_off H.cut (((one_le_div (H.limit i).1).mpr ha.le).trans (le_abs_self _))
  simp [term,curtain,taper,he]

lemma telescope (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), atH h (block Y θ α k) = atH h (Y k) := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have ht : Tendsto (fun h : ℝ => h/α k) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuousAt_id (x := (0:ℝ))).div_const (α k)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [ih,ht.eventually H.cut.2.2.1] with h hh he
    funext a D x
    rw [block,Finset.sum_range_succ,← add_assoc]
    change atH h (block Y θ α k) a D x + _ = _
    rw [hh]
    simp [atH,term,curtain,taper,he]

lemma smooth (p : Probe M) : ContDiffAt ℝ ∞ (p.view expo (full Y θ α)) 0 := by
  obtain ⟨m,hm⟩ := (H.local_fin p.pos).exists
  exact (Weighted.smooth (H.block_cost m) p).congr_of_eventuallyEq (view_eq p hm)

end Chosen

end Corner.Weave
