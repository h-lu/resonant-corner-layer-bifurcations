module
public import Resonant.Locality.Cone

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


def Steps (Ω K : Set (E N)) (z : E N) :=
  ∃ C > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ K, x ∈ Ω → ∃ y,
    ‖y+z‖^2 + ‖y‖^2 ≤ C ∧ segment ℝ x (x+r • (y+z)) ⊆ Ω ∧ segment ℝ x (x+r • y) ⊆ Ω

lemma step (hx : x ∈ Ω) (hr : 0 < r)
    (hs : ∀ t ∈ Icc 0 r, x ∈ Ω → 0 ≤ t → x + t • y ∈ Ω) :
    segment ℝ x (x+r • y) ⊆ Ω := by
  rw [segment_eq_image']
  rintro _ ⟨t,ht,rfl⟩
  simp only [add_sub_cancel_left,smul_smul]
  have hp := mul_nonneg ht.1 hr.le
  exact hs _ ⟨hp,mul_le_of_le_one_left hr.le ht.2⟩ hx hp

lemma steps (hd : Geometry d) (z : E N) : Steps d.Ω d.closed z := by
  refine hd.compact.induction_on (p := fun K => Steps d.Ω K z) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T hs ⟨C,hC,hb⟩
    exact ⟨C,hC,hb.mono fun _ hi _ hx => hi _ (hs hx)⟩
  · rintro S T ⟨C,hC,hb⟩ ⟨D,hD,he⟩
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    filter_upwards [hb,he] with r hr hr' x hx hi
    rcases hx with hx|hx
    · exact (hr _ hx hi).imp fun _ h => ⟨h.1.trans (le_max_left ..),h.2⟩
    exact (hr' _ hx hi).imp fun _ h => ⟨h.1.trans (le_max_right ..),h.2⟩
  intro x hx
  obtain ⟨y,h₁,h₂⟩ := split_directions hd hx z
  obtain ⟨a,ha,h⟩ := eventually_nhds_iff_ball.mp (h₁.and h₂)
  refine ⟨ball x a,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x ha),
    ‖y+z‖^2 + ‖y‖^2+1,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha] with r hr w hw hi
  have ht (t : ℝ) (h₀ : t ∈ Icc 0 r) : (w,t) ∈ ball (x,(0:ℝ)) a := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨mem_ball.mp hw,by simp only [Real.dist_eq,sub_zero,abs_of_nonneg h₀.1]; exact h₀.2.trans_lt hr.2⟩
  exact ⟨y,(lt_add_one _).le,step hi hr.1 (fun t h₀ => (h _ (ht t h₀)).1),
    step hi hr.1 (fun t h₀ => (h _ (ht t h₀)).2)⟩

end Corner.Locality
