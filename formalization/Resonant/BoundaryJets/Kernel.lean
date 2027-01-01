module
public import Resonant.BoundaryJets.Action

@[expose] public noncomputable section
namespace Corner.BoundaryJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open Coast Mobile
variable {B : ℕ → Data N} {P Q F : ℕ → E N → E N} {Φ : E N → E N}
  {X : ℕ → E N} {Y W Z : ℕ → Field N} {b : Bool} {m l : ℕ}
  {M : Motion atTop B d P Q}

abbrev Tensor (N : ℕ) := E N →L[ℝ] E N →L[ℝ] ℝ

lemma trace_lift (T : Tensor N) (ht : ∑ j, T (standard j) (standard j) = 0)
    (hs : ∀ v w, T v w = T w v) (hn : gradient q x ≠ 0)
    (hv : ∀ v w, fderiv ℝ q x w = 0 → T v w = 0) : T = 0 := by
  let L := fderiv ℝ q x
  let u := gradient q x
  have hp : L u ≠ 0 := (grad_dir_pos hn).ne'
  have he (v w : E N) : T v w = L w / L u * T v u := by
    have hz : L (w - (L w / L u) • u) = 0 := by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp,sub_self]
    have hh := hv v _ hz
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
    exact hh
  have h₀ : T u u = 0 := by
    calc
      _ = ∑ i, u i * T (standard i) u := by
        have h := congrArg (fun w => T w u) (vector_sum u)
        simpa only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul] using h.symm
      _ = ∑ i, T (standard i) (standard i) * L u := by
        apply Finset.sum_congr rfl
        intro i _
        have h : u i = L (standard i) := (inner_standard _ i).symm.trans (inner_gradient_left ..)
        rw [h,he (standard i) (standard i),mul_right_comm (_ / _),div_mul_cancel₀ _ hp]
      _ = 0 := by rw [← Finset.sum_mul,ht,zero_mul]
  ext v w
  rw [he v w,hs v u,he u v,h₀,mul_zero,mul_zero]
  rfl

lemma determined (M : Motion atTop B d P Q) (hx : x ∈ d.closed) (T : Tensor N)
    (ht : ∑ j, T (standard j) (standard j) = 0) (hs : ∀ v w, T v w = T w v)
    (ha : ∀ {F Φ}, System M F Φ → ∀ v, T v (Φ x) = 0) : T = 0 := by
  obtain ⟨q,hq,_⟩ := Coast.fixed M.limit
  by_cases hi : x ∈ d.Ω
  · ext v w
    have h := ha (inside_system M hq w) v
    rw [inside,map_smul,smul_eq_mul] at h
    have hp := (hq.negative x hi).ne
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hp hp)
  have he := hq.edge x (M.limit.isOpen.frontier_eq.symm ▸ ⟨hx,hi⟩)
  refine trace_lift T ht hs he.nz fun v w hw => ?_
  have h := ha (tang_system M hq w) v
  rwa [tangent_eq he.zero hw] at h

end Corner.BoundaryJets
