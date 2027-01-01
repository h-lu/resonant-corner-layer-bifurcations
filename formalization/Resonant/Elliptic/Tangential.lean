module
public import Resonant.Elliptic.Holder

/-! Hölder regularity for the gradient of each distinguished directional
derivative on the reflected domain. -/
public noncomputable section
namespace Corner.Elliptic
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
variable {N n : ℕ}
variable {O : Opens (E N)} {u : W O} {A : Coeff N} {V : Field N} {x : E N} {r : ℝ}
variable {e : E N} {D : E N → Form N} {w : W O}

private lemma point_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

lemma differentiated (h : Bounds O A V) (hs : SymmetricOn O A) (hu : Twice u)
    (he : Equation A V u) (hw : Partial u w e) (hd : RegularDirection O A e D) (φ : 𝓓(O,ℝ)) :
    energyFormH1 A 0 0 w (W1p.ofTestFunctionₗ volume O 2 φ) =
      ∫ x in (O : Set (E N)), ⟪flux V u D e x,gradTest φ x⟫ := by
  obtain ⟨h₁,h₂⟩ := parts_sum h hs hu hw hd φ
  obtain ⟨hi,hi'⟩ := energy_test h u (dirTest φ e)
  obtain ⟨hj,hj'⟩ := energy_test h w φ
  let v : W₀ O := ⟨W1p.ofTestFunctionₗ volume O 2 (dirTest φ e),
    W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
  have hv := he v
  rw [h.split,show (v : W O) = W1p.ofTestFunctionₗ volume O 2 (dirTest φ e) from rfl,
    hi'] at hv
  have hk := h.int_lower u (W1p.ofTestFunctionₗ volume O 2 (dirTest φ e))
  rw [hj',← add_zero (∫ x in (O : Set (E N)), op A x (gradTest φ x) (W1p.gradient w x)),
    ← hv,← integral_add hi hk,← integral_add hj (point_add hi hk)]
  conv_lhs => rw [← sub_zero (∫ _ in _, _),← h₂,← integral_sub (point_add hj (point_add hi hk)) h₁]
  refine integral_congr_ae ?_
  filter_upwards [ae_precise u,ae_grad u,W1p.value_ofTestFunctionₗ_ae
    (mu := volume) (p := 2) (dirTest φ e)] with x hx hg hφ
  simp only [inner_flux,hφ,dirTest_eq,hx,hg]
  ring

lemma holder_divergence {O : Opens (E (n+1))} {A : Coeff (n+1)} {V : Field (n+1)}
    (h : Bounds O A V) {w : W O} {G : E (n+1) → E (n+1)} (hg : LocHalf O G)
    (he : ∀ φ : 𝓓(O,ℝ), energyFormH1 A 0 0 w (W1p.ofTestFunctionₗ volume O 2 φ) =
      ∫ x in (O : Set (E (n+1))), ⟪G x,gradTest φ x⟫) : LocHalf O (preciseGrad w) := by
  intro x hx
  obtain ⟨l,L,hell⟩ := h.elliptic
  obtain ⟨K,hK⟩ := h.lip
  obtain ⟨T,hT,Kg,hKg⟩ := hg x hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (O.isOpen.mem_nhds hx) (inter_mem hT (ball_mem_nhds x (by norm_num : (0:ℝ) < 1/2))))
  have ht : thickening (r/2) (ball x (r/2)) ⊆ ball x r :=
    (Metric.thickening_ball _ _ _).trans (ball_subset_ball (by linarith))
  have hO := hs.trans inter_subset_left
  obtain ⟨Ka,hKa⟩ := half_of_lip (hK.mono (ht.trans hO))
    ((ht.trans hs).trans (inter_subset_right.trans inter_subset_right))
  have hG := hKg.mono ((ht.trans hs).trans (inter_subset_right.trans inter_subset_left))
  obtain ⟨C,_,hC⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) half_pos' half_lt_one (lam := l) (Lam := L) (M := (Ka:ℝ)*(r/2)^(half:ℝ))
  have hh := hC (u := w) (S := ball x (r/2)) (R := r/2)
    (hell.mono_set ((ball_subset_ball (by linarith)).trans hO)) hKa hG le_rfl he
    (half_pos hr) (ht.trans hO)
  exact ⟨_,ball_mem_nhds _ (half_pos hr),_,hh⟩

lemma tangent_c1 (hN : 0 < N) (h : Bounds O A V) (hs : SymmetricOn O A)
    (hv : LocHalf O V) (hu : Twice u) (he : Equation A V u)
    (hd : RegularDirection O A e D) :
    ContDiffOn ℝ 1 (fun x => ⟪gradient (precise u) x,e⟫) (O : Set (E N)) := by
  cases N with
  | zero => exact (Nat.lt_irrefl _ hN).elim
  | succ n =>
    obtain ⟨w,hw⟩ := hu e
    have hg := holder_grad h he
    have hh := holder_divergence h (holder_flux hg hd hv) (differentiated h hs hu he hw hd)
    exact (precise_smooth hh).1.congr (partial_precise hg hw).symm

end Corner.Elliptic
