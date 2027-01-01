module
public import Resonant.SeedEstimate.Angle

@[expose] public noncomputable section
namespace Corner.SeedEstimate
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z : E N → Line} {F G T : Family N} {L : ℕ → Line} {W : Coeff N}
open Shell ShellInvariant
open SeedSeries Velocity
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

def sample (i : ℕ) (Y : E N → Line) : Family N := fun h x => h^i*Y x (fast h x)

def finiteSum (W : Coeff N) (j : ℕ) := ∑ i ∈ Finset.range (j+1), sample i (W i)

lemma scale (hh : 0 < h) (x : E N) : h * fast h x = rho x := mul_div_cancel₀ _ hh.ne'

lemma sample_rate (hy : Vanish O m Y) (hk : IsCompact K) (hs : K ⊆ O) (i : ℕ) :
    Rate K (i+m) (sample i Y) := by
  obtain ⟨P,hP,hp⟩ := hy.bound hk hs
  refine ⟨_,(Major.coord.pow m).mul hP,?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh x hx
  change 0 < h at hh
  rw [sample,abs_mul,abs_of_pos (pow_pos hh _)]
  refine (mul_le_mul_of_nonneg_left (hp x hx (fast h x)) (pow_nonneg hh.le i)).trans_eq ?_
  have he : |rho x| = h * |fast h x| := by
    rw [← scale hh x,abs_mul,abs_of_pos hh]
  rw [he,mul_pow,pow_add]
  ring

lemma sample_sub (i : ℕ) (Y Z : E N → Line) : sample i (Y-Z) = sample i Y - sample i Z := by
  ext h x
  simp [sample,mul_sub]

lemma sample_share (ho : Patch O) (hN : 3 ≤ N) (hy : Tier O m (Quad O) Y)
    (hx : x ∈ O) (i : ℕ) (h : ℝ) : sample i Y h x = share (sample i Y) h x := by
  have hn := ho.ne hx
  have hr := hy.ray hN ho (direction_mem hn) (norm_pos_iff.mpr hn)
    (by rwa [radial hn]) (fast h x)
  have he := quad_ray (direction_mem hn) (norm_pos_iff.mpr hn)
  rw [radial hn] at hr he
  have ht : fast h (‖x‖ • pole N) = fast h x := by rw [fast,fast,rho,rho,coord_norm (by omega)]
  rw [share,sample,sample,ht,hr,← he,mul_left_comm]

lemma sample_angular (he : Split O k i Y) (ho : Patch O) (hN : 3 ≤ N)
    (hs : slab N a ⊆ O) :
    Rate (slab N a) (2*k+2) (remain (sample i Y)) := by
  obtain ⟨Z,hz,hr⟩ := he
  have h := (sample_rate hr (compact (by omega) a) hs i).weaken
    (by omega : 2*k+2 ≤ i+(2*k+2-i))
  have ht := h.remain (by omega) (fun _ hx => hx.1) (fun _ hx => slab_pole (by omega) hx)
  rw [sample_sub,remain_sub] at ht
  refine ht.congr (Eventually.of_forall fun h x hx => ?_)
  rw [Pi.sub_apply,Pi.sub_apply,show remain (sample i Z) h x = 0 from
    sub_eq_zero.mpr (sample_share ho hN hz (hs hx) i h),sub_zero]

end Corner.SeedEstimate
