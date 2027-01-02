module
public import Resonant.Band.Remainder

@[expose] public noncomputable section
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


lemma square (q : Point) : 1+q.p.1^2 ≤ W q ^ 2 := by
  have ht := q.inside
  unfold W width
  have hr : 0 ≤ Rlog q.h := sq_nonneg _
  nlinarith [sq_le_sq.mpr (ht.trans (le_abs_self _))]

lemma first_bound (hm : ModelSmooth M) :
    (fun q => q.h * M.first q.p.1 q.p.2) =O[limit] T := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨C,hC,hb⟩,_⟩ := hm
  apply IsBigO.of_bound C
  filter_upwards [pos] with q hq
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hq,Real.norm_eq_abs,
    T,abs_of_pos (rate_pos hq),rate,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ((hb ..).trans (mul_le_mul_of_nonneg_left (square q) hC.le)) hq.le

theorem torus {f : Revolution} {K : Set ℝ} {A : ℝ → Cylinder}
    (hm : ModelSmooth (A ρ)) (hs : InnerSum v f K A) (hr : ρ ∈ K) : Tube v (A ρ) := by
  obtain ⟨y,U,χ,θ,ε,hθ,he,_,hy,_,_,hi⟩ := hs
  obtain ⟨_,_,_,h0,h1,_⟩ := (hy ρ hr).2.1
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), θ (h / ε 0) = 1 := by
    have ht : Tendsto (fun h : ℝ => h / ε 0) (𝓝[>] 0) (𝓝 (0/ε 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const _
    rw [zero_div] at ht
    exact ht.eventually hθ.2.2.1
  let F := fun q : Point => ∑' j, scaledTerm A U θ ε j ρ q.h q.p.1 q.p.2
  let G := fun q : Point => q.h * (A ρ).first q.p.1 q.p.2
  have hd : (fun q => F q - G q) =O[limit] Point.h := by
    apply IsBigO.of_bound 2
    filter_upwards [pos,tend.eventually hi,tend.eventually ht,
      tend.eventually (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))] with q hq hu hc hsmall
    have hg : G q = scaledTerm A U θ ε 0 ρ q.h q.p.1 q.p.2 := by
      simp [G,scaledTerm,h1,hc]
    rw [hg,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hq]
    apply series hq hsmall
    intro j
    have ha := (hu ρ hr _ q.inside q.p.2).2.2 j 0 (Nat.zero_le _)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Real.exp_zero,mul_one] using ha
  have hf : F =O[limit] T := (hd.trans (Band.he.trans et)).congr_of_sub.mpr (first_bound hm)
  apply tube_of_diff (frame hm)
  refine (hf.const_mul_left 2).congr' ?_ EventuallyEq.rfl
  filter_upwards [tend.eventually hi] with q hq
  rw [pot,(hq ρ hr _ q.inside q.p.2).2.1,h0,mul_div_cancel_left₀ _ ((frame hm).pos _).ne']
  unfold F
  ring


end Corner.Band
