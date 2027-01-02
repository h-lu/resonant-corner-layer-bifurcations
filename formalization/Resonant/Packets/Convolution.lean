module
public import Resonant.Orbit.Spectrum

@[expose] public noncomputable section
namespace Corner.Packets
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g f₀ g₀ : Wave} {U V W : WaveJet} {D : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {r k n : ℕ} {p q : ℝ × ℝ}

open Meridian
variable {M : Fin r → Cylinder} {u w u₀ u₁ : Packet r} {i j : Fin r} {l m d : ℤ}
  {Y Y₀ Y₁ W₀ : FormPacket r} {S : Scale} {α β : ℂ} {e : Fin k → Packet r}

open Function

lemma off {E : Type} [Zero E] {u : ℤ → E} (h : (support u).Finite) {m : ℤ}
    (hm : m ∉ h.toFinset) : u m = 0 := not_ne_iff.mp (fun hh => hm (h.mem_toFinset.mpr hh))

lemma summable_on {E : Type} [Zero E] {u : ℤ → E} (h : (support u).Finite)
    {F : Type} [AddCommMonoid F] [TopologicalSpace F] {b : ℤ → F}
    (hz : ∀ m, u m = 0 → b m = 0) : Summable b :=
  (hasSum_sum_of_ne_finset_zero (s := h.toFinset) (fun m hm => hz m (off h hm))).summable

def convolution (u : ℤ → Wave) (m : ℤ) : Wave :=
  fun z x => ∑' j, u j z x * u (m-j) z x

lemma convolution_eq {u : ℤ → Wave} (hu : (support u).Finite) (m : ℤ) :
    convolution u m = ∑ j ∈ hu.toFinset, u j * u (m-j) := by
  funext z x
  rw [convolution,Finset.sum_apply,Finset.sum_apply]
  exact tsum_eq_sum fun j hj => by simp [off hu hj]

lemma convolution_rapid {u : ℤ → Wave} (hu : (support u).Finite) (hr : ∀ m, rapidWave (u m))
    (m : ℤ) : rapidWave (convolution u m) := by
  rw [convolution_eq hu]
  exact sum_rapid _ fun _ _ => mul_rapid (hr _) (hr _)

lemma convolution_zero {u : ℤ → Wave} (h : ∀ j, u j = 0 ∨ u (m-j) = 0) :
    convolution u m = 0 := by
  funext z x
  refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
  intro j
  rcases h j with he|he <;> simp [he]

lemma convolution_support {u : ℤ → Wave} (hu : (support u).Finite) :
    (support (convolution u)).Finite := by
  refine ((hu.prod hu).image (fun p => p.1+p.2)).subset ?_
  intro m hm
  by_contra he
  apply hm
  refine convolution_zero fun j => or_iff_not_imp_left.mpr fun hj => ?_
  by_contra hk
  exact he ⟨(j,m-j),⟨hj,hk⟩,add_sub_cancel _ _⟩

lemma convolution_conj {u : ℤ → Wave} (he : ∀ m, u (-m) = conjugateWave (u m)) (m : ℤ) :
    convolution u (-m) = conjugateWave (convolution u m) := by
  funext z x
  rw [conjugateWave,convolution,convolution,tsum_star,← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro j
  change u (-j) z x * u (-m - -j) z x = _
  rw [show -m - -j = -(m-j) by abel,he j,he (m-j),star_mul,mul_comm]
  rfl

lemma cauchy {a : ℤ → ℂ} (ha : (support a).Finite) :
    (∑' m : ℤ, ∑' j : ℤ, a j * a (m-j)) = (∑' m, a m)^2 := by
  have hs := summable_on (b := a) ha (fun _ h => h)
  have he (m : ℤ) : (∑' j : ℤ, a j * a (m-j)) = ∑ j ∈ ha.toFinset, a j * a (m-j) :=
    tsum_eq_sum fun j hj => by rw [off ha hj,zero_mul]
  have ht (j : ℤ) : Summable (fun m => a j * a (m-j)) :=
    ((Equiv.subRight j).summable_iff.mpr hs).mul_left _
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun j _ => ht j),pow_two]
  simp_rw [tsum_mul_left,show ∀ j : ℤ, (∑' m, a (m-j)) = ∑' m, a m from
    fun j => (Equiv.subRight j).tsum_eq a]
  rw [← Finset.sum_mul,tsum_eq_sum fun i hi => off ha hi]


end Corner.Packets
