module
public import Resonant.Coast.Surface

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

lemma leaves (hd : Geometry d) (H : Defining d q) (hx : x ∈ frontier d.Ω)
    (hv : 0 < fderiv ℝ q x a) :
    ∃ t ∈ Ioc (0:ℝ) 1, x+t • a ∉ d.closed := by
  have h := H.edge x hx
  have ht := (h.diff.hasFDerivAt.hasLineDerivAt a).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT one_pos
  obtain ⟨t,⟨ht₀,ht₁⟩,hi⟩ := (h₀.and (ht.eventually (Ioi_mem_nhds hv))).exists
  have hp : 0 < t := ht₀
  simp only [smul_eq_mul,h.zero,sub_zero] at hi
  have he := pos_of_mul_pos_right hi (inv_pos.mpr hp).le
  refine ⟨t,⟨hp,ht₁⟩,fun h' => ?_⟩
  by_cases hi' : x+t • a ∈ d.Ω
  · exact (H.negative _ hi').not_ge he.le
  have h₀ : x+t • a ∈ frontier d.Ω := hd.isOpen.frontier_eq.symm ▸ ⟨h',hi'⟩
  exact he.ne' (H.edge _ h₀).zero

lemma meets (hd : Geometry d) (H : Defining d q) (hx : x ∈ frontier d.Ω)
    (hy : y ∈ d.closed) (hv : 0 < fderiv ℝ q x (y-x)) :
    ∃ t ∈ Ioc (0:ℝ) 1, x+t • (y-x) ∈ frontier d.Ω := by
  by_cases hi : y ∈ d.Ω
  · obtain ⟨t,ht,he⟩ := leaves hd H hx hv
    let P := fun t : ℝ => x+t • (y-x)
    have hp : Continuous P := by unfold P; fun_prop
    have hg : IsPreconnected (P '' Ioc (0:ℝ) 1) :=
      isPreconnected_Ioc.image P hp.continuousOn
    by_contra! hn
    have hs : P '' Ioc (0:ℝ) 1 ⊆ d.Ω ∪ d.closedᶜ := by
      rintro _ ⟨t,ht,rfl⟩
      by_cases hh : P t ∈ d.closed
      · exact Or.inl (by
          by_contra hi'
          exact hn _ ht (hd.isOpen.frontier_eq.symm ▸ ⟨hh,hi'⟩))
      exact Or.inr hh
    obtain ⟨z,_,h₁,h₂⟩ := hg _ _ hd.isOpen isClosed_closure.isOpen_compl hs
      ⟨y,⟨1,⟨one_pos,le_rfl⟩,by simp [P]⟩,hi⟩ ⟨P t,mem_image_of_mem _ ht,he⟩
    exact h₂ (subset_closure h₁)
  exact ⟨1,⟨one_pos,le_rfl⟩,by simpa using
    (show y ∈ frontier d.Ω from hd.isOpen.frontier_eq.symm ▸ ⟨hy,hi⟩)⟩

def normal (q : Field N) (x : E N) := ‖gradient q x‖⁻¹ • gradient q x

lemma Defining.out (H : Defining d q) (hx : x ∈ frontier d.Ω) :
    Outward d.Ω x (normal q x) :=
  ⟨q,H.smooth _ (frontier_subset_closure hx),(H.edge _ hx).zero,
    (H.edge _ hx).nz,(H.edge _ hx).sign,rfl⟩

lemma closed_chord (hd : Geometry d) (H : Defining d q) (hC : 0 < C)
    (hx : x ∈ frontier d.Ω)
    (h : ∀ y ∈ frontier d.Ω, ⟪normal q x,y-x⟫ ≤ C*dist x y^2) (hy : y ∈ d.closed) :
    ⟪normal q x,y-x⟫ ≤ C*dist x y^2 := by
  by_contra! hn
  have hp : 0 < ⟪normal q x,y-x⟫ := (by positivity : 0 ≤ C*dist x y^2).trans_lt hn
  rw [normal,real_inner_smul_left,inner_gradient_left] at hp
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := meets hd H hx hy
    (pos_of_mul_pos_right hp (inv_nonneg.mpr (norm_nonneg _)))
  have hh := h _ he
  rw [add_sub_cancel_left,real_inner_smul_right,dist_comm,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_of_nonneg ht.le,← dist_eq_norm,dist_comm y x,mul_pow] at hh
  have he' := mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith)
    (by positivity : 0 ≤ C*dist x y^2)
  linarith [mul_lt_mul_of_pos_left hn ht]

lemma normal_derivative (q : Field N) (x : E N) :
    fderiv ℝ q x (normal q x) = ‖gradient q x‖ := by
  rw [normal,map_smul,smul_eq_mul,← inner_gradient_left,real_inner_self_eq_norm_sq]
  by_cases h : ‖gradient q x‖ = 0
  · simp [h]
  rw [sq,inv_mul_cancel_left₀ h]

end Corner.Coast
