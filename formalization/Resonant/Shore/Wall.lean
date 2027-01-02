module
public import Resonant.Shore.Frame

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}


lemma frame_width (hs : SmoothCompactData S) :
    ∃ r > 0, ∀ d ∈ S, ∀ x ∈ frontier d.Ω, ∀ t : ℝ, |t| < r → Regular d x t := by
  by_contra! hn
  choose B hb X hx s ht hh using fun i : ℕ => hn ((i:ℝ)+1)⁻¹ (by positivity)
  obtain ⟨σ,hσ,d,_,P,Q,M,W,x,_,hw,hu,he⟩ := Mobile.select (B := B) (X := X) hs hb
    (fun i => frontier_subset_closure (hx i))
  have hW (i) : W i ∈ frontier d.Ω := by
    have h : P i (W i) ∈ frontier ((B ∘ σ) i).Ω := by rw [he]; exact hx _
    have h' := edge_map (M.coord i).symm (M.valid i) M.limit h
    rwa [((M.coord i).forward _ (hw i)).2.2] at h'
  have hx' := isClosed_frontier.mem_of_tendsto hu (Eventually.of_forall hW)
  have h₀ : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h₁ : Tendsto s atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero s).mpr
    (squeeze_zero (fun _ => abs_nonneg _) (fun i => (ht i).le) h₀)
  obtain ⟨i,hi⟩ := (frame_regular M hW hx' hu (h₁.comp hσ.tendsto_atTop)).exists
  rw [he] at hi
  exact hh _ hi

lemma wall (hs : SmoothCompactData S) : ∃ r > 0, ∀ d ∈ S, Wall d r := by
  obtain ⟨C,hC,h⟩ := chords hs
  obtain ⟨r,hr,hf⟩ := frame_width hs
  refine ⟨min r (1/(4*C)),by positivity,fun d hd => ⟨by positivity,?_⟩⟩
  intro y hy t ht
  obtain ⟨hr,hb⟩ := lt_min_iff.mp ht
  have hg := hs.1 _ hd
  have hw := h _ hd
  have h₀ : 2 * |t| * C ≤ 1/2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 4*C)).mp hb]
  have he := hw.coords hg hy h₀
  refine ⟨he,hw.oriented hg hC hy h₀,?_⟩
  obtain ⟨p,hp,hp',hi⟩ := hf _ hd _ hy t hr
  have hz : foot d (ray d y t) = y := congrArg Prod.fst he
  exact (invert_frame hg (p := p) (x := ray d y t) (by rwa [hz]) (by rwa [hz])
    (hw.cont hg hy h₀) (by rwa [he])).1.of_le (by simp)

end Corner.Shore
