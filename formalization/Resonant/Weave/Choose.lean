module
public import Resonant.Weave.Taper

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


def term (Y : ℕ → Piece N) (θ : Line) (n : ℕ) (a : ℝ) :=
  curtain θ a * (Y (n+1) - Y n)

def Small (M : Setup N) (f : Piece N) (n : ℕ) :=
  ∀ p : Probe M, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (p.view expo f) 0‖ ≤ weightN n * p.h^((n:ℝ)+1)

def Global (M : Setup N) (Y : ℕ → Piece N) :=
  BoundedSeries (id : Probe M → Probe M) expo Y

lemma up_to {w : ι → ℝ} {x : ι → X} {F : ι → X → ℝ}
    (h : Weighted w x F) (n : ℕ) :
    ∃ C > 0, ∀ i, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (F i) (x i)‖ ≤ C*w i := by
  obtain ⟨C,hC,hb⟩ := h.normed.orders n
  refine ⟨C,zero_lt_one.trans_le hC,fun i k hk => ?_⟩
  have hh := hb i k hk
  rwa [iteratedFDeriv_const_smul_apply ((h.smooth i).of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (h.pos i)).le,inv_mul_le_iff₀ (h.pos i),mul_comm] at hh

lemma shrink (hy : Global M Y) (hθ : Cut θ 1) (n : ℕ) :
    ∃ a ∈ Ioo (0:ℝ) (1/(n+1:ℝ)), Small M (term Y θ n a) n := by
  let I := Probe M × Ioi (0:ℝ)
  have ht := gated (((hy n).2.2).reindex (fun i : I => i.1)) hθ
    (fun i => i.2.val) (fun i => i.2.property)
  obtain ⟨C,hC,hb⟩ := up_to ht n
  have hp := weightN_pos n
  obtain ⟨a,ha,ha'⟩ := exists_between (show 0 < min (1/(n+1:ℝ)) (weightN n/C) by positivity)
  refine ⟨a,⟨ha,(lt_min_iff.mp ha').1⟩,fun p k hk => ?_⟩
  rcases le_or_gt p.h a with hh|hh
  · have hc := hh.trans (lt_min_iff.mp ha').2.le
    have hl : C*p.h ≤ weightN n := by rw [mul_comm]; exact (le_div_iff₀ hC).mp hc
    refine (hb (p,⟨a,ha⟩) k hk).trans ?_
    change C*p.h^((n:ℝ)+2) ≤ _
    rw [show (n:ℝ)+2 = 1+((n:ℝ)+1) by ring, Real.rpow_add p.pos,Real.rpow_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (p.pow _).le
  have he : p.view expo (term Y θ n a) =ᶠ[𝓝 0] 0 := by
    filter_upwards [dark (L := expo) hθ ha p hh] with z hz
    change p.view expo (curtain θ a) z * p.view expo (Y (n+1)-Y n) z = 0
    rw [hz,Pi.zero_apply,zero_mul]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  simp
  exact (mul_pos hp (p.pow _)).le

structure Chosen (M : Setup N) (Y : ℕ → Piece N) (θ : Line) (α : ℕ → ℝ) : Prop where
  series : Global M Y
  cut : Cut θ 1
  limit : ∀ n : ℕ, α n ∈ Ioo (0:ℝ) (1/(n+1:ℝ))
  estimate : ∀ n, Small M (term Y θ n (α n)) n

lemma selection (hy : Global M Y) : ∃ θ α, Chosen M Y θ α := by
  obtain ⟨θ,hθ⟩ := cut_exists one_pos
  choose α hα hb using shrink hy hθ
  exact ⟨θ,α,hy,hθ,hα,hb⟩

end Corner.Weave
