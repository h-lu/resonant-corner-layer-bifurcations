module
public import Resonant.Polarization.Symmetric

@[expose] public noncomputable section
namespace Corner.Polarization
open Set Filter Topology Equiv
open scoped Classical ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {j k n N : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : B → ℝ} {x : B} {A : B [×n]→L[ℝ] ℝ} {c ε : ℝ}

open Finset

def unused (g : Fin n → Fin n) : Finset (Fin n) :=
  univ.filter fun i => ∀ j, g j ≠ i

lemma unused_empty (g : Fin n → Fin n) :
    unused g = ∅ ↔ Function.Surjective g := by
  simp [unused,Finset.ext_iff,Function.Surjective]

lemma expand (A : B [×n]→L[ℝ] ℝ) (z : Fin n → B) (s : Finset (Fin n)) :
    A (fun _ => ∑ i ∈ univ \ s, z i) =
      ∑ g : Fin n → Fin n, if s ⊆ unused g then A (z ∘ g) else 0 := by
  have h : (Fintype.piFinset fun _ : Fin n => univ \ s) =
      univ.filter (fun g : Fin n → Fin n => s ⊆ unused g) := by
    ext g
    simp only [Fintype.mem_piFinset,Finset.mem_sdiff,Finset.mem_univ,true_and,mem_filter,subset_iff,unused]
    exact ⟨fun h i hi j he => h j (he.symm ▸ hi),fun h j hj => h hj j rfl⟩
  rw [← Finset.sum_filter,← h]
  exact A.toMultilinearMap.map_sum_finset (α := fun _ => Fin n) (fun _ j => z j) (fun _ => univ \ s)

lemma weight (g : Fin n → Fin n) (a : ℝ) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1:ℝ)^s.card * (if s ⊆ unused g then a else 0)) =
        if Function.Surjective g then a else 0 := by
  have h : (univ : Finset (Fin n)).powerset.filter (fun s => s ⊆ unused g) = (unused g).powerset := by
    ext
    simp
  have hu : (∑ s ∈ (unused g).powerset, (-1:ℝ)^s.card) =
      if unused g = ∅ then 1 else 0 := by
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := unused g))
  simp only [mul_ite,mul_zero,← Finset.sum_filter,h,← Finset.sum_mul,hu,unused_empty,
    ite_mul,one_mul,zero_mul]

lemma formula (A : B [×n]→L[ℝ] ℝ) (z : Fin n → B) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1:ℝ)^s.card * A (fun _ => ∑ i ∈ univ \ s, z i)) =
        ∑ σ : Perm (Fin n), A (z ∘ σ) := by
  simp_rw [expand A z,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [weight]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => (σ : Fin n → Fin n)) (fun σ _ =>
    mem_filter.mpr ⟨mem_univ _,σ.surjective⟩) (fun _ _ _ _ h => Equiv.coe_fn_injective h)
    (fun g hg => ?_) (fun _ _ => rfl)
  exact ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp (mem_filter.mp hg).2),mem_univ _,rfl⟩

end Corner.Polarization
