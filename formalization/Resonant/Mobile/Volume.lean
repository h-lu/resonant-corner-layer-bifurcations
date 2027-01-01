module
public import Resonant.Mobile.Barrier

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
open Physical Outside Locality Nonlinear Folds Reduce
variable {B B' : Base N} {F G : Family N} {C M : ℝ}

lemma volume_bound (hs : SmoothCompactData S) :
    ∃ K > 0, ∀ d ∈ S, ∀ T ⊆ d.closed, volume.real T ≤ K := by
  obtain ⟨C,hC,h⟩ := size hs
  have hp := omega_pos N
  refine ⟨C^N * omega N,by positivity,fun d hd T hT => ?_⟩
  rw [← closed_volume (0 : E N) hC.le]
  exact measureReal_mono (fun x hx => mem_closedBall_zero_iff.mpr (h _ hd x (hT hx)))
    (isCompact_closedBall ..).measure_lt_top.ne

lemma neighborhood (hs : SmoothCompactData S) (ha : 0 < a) :
    ∃ r > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S,
      ∀ x ∈ Counting.core d a h, closedBall x r ⊆ d.Ω := by
  obtain ⟨r,hr,h⟩ := hs.2.1
  obtain ⟨C,_,h'⟩ := thickness hs ha
  refine ⟨r/3,by positivity,?_⟩
  filter_upwards [h',small_product C (by positivity : 0 < r/3)] with t ht hi d hd x hx
  obtain ⟨y,hy,s,hs',rfl⟩ := ht _ hd _ hx.1 hx.2
  have he := (tube_distance (hs.1 _ hd) hy s).trans_le ((abs_le.mpr hs').trans hi)
  exact fun z hz => ball_inside (hs.1 _ hd) hy (show 2*r/3 < d.r₀ by linarith [(h _ hd).1])
    (mem_closedBall.mpr (by linarith [mem_closedBall.mp hz,dist_triangle z (d.atR y s) y]))

lemma population (hs : SmoothCompactData S) (hc : 0 < c) (hC : 0 < C) :
    ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ F : Family N,
      Counting.Lower d F c C h → ∀ n, Count d h (F h) (Iic 1) n → n*h^N ≤ M := by
  obtain ⟨a,ha,hA,r,hr,hl⟩ := Counting.local_parameters hc hC
  obtain ⟨b,hb,h⟩ := neighborhood hs ha
  obtain ⟨K,hK,h'⟩ := volume_bound hs
  have hp := omega_pos N
  refine ⟨8*K/(r^N*omega N),by positivity,?_⟩
  filter_upwards [h,small_product r hb] with t ht hi d hd F hF n hn
  have hu : Counting.core d a t ⊆ d.Ω := fun _ hx => ht _ hd _ hx (mem_closedBall_self hb.le)
  have hh := Counting.size_le hF hn hA hr hl hu (fun x hx =>
    (closedBall_subset_closedBall hi).trans (ht _ hd x hx))
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left (h' _ hd _ (hu.trans subset_closure))
    (by norm_num)))
  rw [mul_pow]; exact le_of_eq (by ring)

lemma number (hs : SmoothCompactData S) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ B : Base N, B.d ∈ S → ∀ F : Family N,
      Counting.Lower B.d F c C h → ∀ A : Resolution B h (F h),
      ∀ j, A.val j ≤ 1 → 2*((j:ℝ)+1)*h^(N+1) < 1 := by
  obtain ⟨M,hM,h⟩ := population hs hc hC
  filter_upwards [h,Ioo_mem_nhdsGT (by positivity : 0 < 1/(2*M))] with t ht hi B hd F hF A j hj
  obtain ⟨_,m,n,_,hc,_,hn⟩ := order A j
  have he := A.count (bddAbove_Iic (a := (1:ℝ)))
  have h₀ := ht _ hd F hF _ he
  have h₂ : ((j:ℝ)+1)*t^N ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hi.1.le N)) h₀
    exact_mod_cast hn.trans (count_mono (Iic_subset_Iic.mpr hj) hc he)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right h₂ hi.1.le,(lt_div_iff₀ (by positivity)).mp hi.2]


end Corner.Mobile
