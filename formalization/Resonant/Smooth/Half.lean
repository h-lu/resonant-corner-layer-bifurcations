module
public import Resonant.Nonlinear.Regular

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


def Half {A : Type*} [PseudoMetricSpace A] (x : E N) (f : E N → A) :=
  ∃ T ∈ 𝓝 x, ∃ K, HolderOnWith K half f T

namespace Half
variable {P Q R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]
  {p q : E N → P} {w : E N → Q}

omit [NormedSpace ℝ P] in
lemma continuous (h : Half x p) : ContinuousAt p x := by
  obtain ⟨T,hT,K,hK⟩ := h
  exact (hK.continuousOn half_pos').continuousAt hT

omit [NormedSpace ℝ P] in
lemma eventually (h : Half x p) : ∀ᶠ y in 𝓝 x, Half y p := by
  obtain ⟨T,hT,K,hK⟩ := h
  exact (eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 x, y ∈ T from hT)).mono
    fun _ h => ⟨T,h,K,hK⟩

omit [NormedSpace ℝ P] in
lemma congr (h : Half x p) (he : q =ᶠ[𝓝 x] p) : Half x q := by
  obtain ⟨T,hT,K,hK⟩ := h
  exact ⟨T ∩ {y | q y = p y},inter_mem hT he,K,
    (hK.mono inter_subset_left).congr (fun _ hy => hy.2.symm)⟩

omit [NormedSpace ℝ P] in
lemma of_lip {T : Set (E N)} {K : ℝ≥0} (hT : T ∈ 𝓝 x) (h : LipschitzOnWith K p T) :
    Half x p :=
  ⟨T ∩ ball x (1/2),inter_mem hT (ball_mem_nhds x (by norm_num)),
    half_of_lip (h.mono inter_subset_left) inter_subset_right⟩

lemma of_c1 (hc : ContDiffAt ℝ 1 p x) : Half x p := by
  obtain ⟨K,T,hT,h⟩ := hc.exists_lipschitzOnWith
  exact of_lip hT h

omit [NormedSpace ℝ P] in
lemma const (c : P) : Half x (fun _ => c) :=
  of_lip univ_mem (LipschitzWith.const _).lipschitzOnWith

omit [NormedSpace ℝ P] in
lemma comp_lip {T : Set (E N)} {K : ℝ≥0} (h : Half (F x) p)
    (hT : T ∈ 𝓝 x) (hc : LipschitzOnWith K F T) : Half x (p ∘ F) := by
  obtain ⟨S,hS,L,hL⟩ := h
  have ht : F ⁻¹' S ∈ 𝓝 x := (hc.continuousOn.continuousAt hT) hS
  have he := hL.comp (hc.mono (inter_subset_left (t := F ⁻¹' S))).holderOnWith (fun _ h => h.2)
  rw [mul_one] at he
  exact ⟨_,inter_mem hT ht,_,he⟩

omit [NormedSpace ℝ P] in
lemma comp (h : Half (F x) p) (hF : ContDiffAt ℝ 1 F x) : Half x (p ∘ F) := by
  obtain ⟨K,T,hT,hL⟩ := hF.exists_lipschitzOnWith
  exact comp_lip h hT hL

lemma map {l : P → Q} (h : Half x p) (hl : ContDiffAt ℝ 1 l (p x)) :
    Half x (fun y => l (p y)) := by
  obtain ⟨K,T,hT,hL⟩ := hl.exists_lipschitzOnWith
  have ht : p ⁻¹' T ∈ 𝓝 x := h.continuous hT
  obtain ⟨S,hS,C,hC⟩ := h
  have he := hL.holderOnWith.comp (hC.mono (inter_subset_left (t := p ⁻¹' T))) (fun _ h => h.2)
  rw [one_mul] at he
  exact ⟨_,inter_mem hS ht,_,he⟩

omit [NormedSpace ℝ P] in
lemma add (h : Half x p) (h' : Half x q) : Half x (fun y => p y + q y) := by
  obtain ⟨T,hT,K,hK⟩ := h
  obtain ⟨S,hS,L,hL⟩ := h'
  exact ⟨T ∩ S,inter_mem hT hS,_,(hK.mono inter_subset_left).add (hL.mono inter_subset_right)⟩

omit [NormedSpace ℝ P] in
lemma sub (h : Half x p) (h' : Half x q) : Half x (fun y => p y - q y) := by
  obtain ⟨T,hT,K,hK⟩ := h
  obtain ⟨S,hS,L,hL⟩ := h'
  exact ⟨T ∩ S,inter_mem hT hS,_,(hK.mono inter_subset_left).sub (hL.mono inter_subset_right)⟩

lemma bil (h : Half x p) (h' : Half x w) (L : P →L[ℝ] Q →L[ℝ] R) :
    Half x (fun y => L (p y) (w y)) := by
  obtain ⟨T,hT,K,hK⟩ := h
  obtain ⟨S,hS,K',hL⟩ := h'
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hT hS)
  exact ⟨_,closedBall_mem_nhds x hr,L.exists_holderOnWith_comp₂_of_isCompact
    (isCompact_closedBall x r) half_pos' (hK.mono (hs.trans inter_subset_left))
      (hL.mono (hs.trans inter_subset_right))⟩

lemma mul (h : Half x f) (h' : Half x g) : Half x (fun y => f y * g y) :=
  h.bil h' (ContinuousLinearMap.mul ℝ ℝ)
lemma inv (h : Half x f) (hn : f x ≠ 0) : Half x (fun y => (f y)⁻¹) :=
  h.map (l := fun y => y⁻¹) (contDiffAt_id.inv hn)
lemma div (h : Half x f) (h' : Half x g) (hn : g x ≠ 0) :
    Half x (fun y => f y / g y) := by
  simp only [div_eq_mul_inv]
  exact h.mul (h'.inv hn)
lemma neg (h : Half x f) : Half x (fun y => -f y) :=
  h.map (l := fun y => -y) contDiffAt_id.neg

omit [NormedSpace ℝ P] in
lemma sum {ι : Type*} {s : Finset ι} {g : ι → E N → P}
    (h : ∀ i ∈ s, Half x (g i)) : Half x (fun y => ∑ i ∈ s, g i y) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (const (x := x) (0:P))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Half


end Corner.Up

