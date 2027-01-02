module
public import Resonant.SingularPatch.Mild
public import Resonant.PhaseCount.Pieces

@[expose] public noncomputable section
namespace Corner.SingularPatch
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)
open RootMotion
variable {M : ℕ} {C₀ : ℝ} {V : ℝ × E k → Field N} {v : Normal}

lemma eight (he : AtEnd d U f χ true o (timeH H t) t r B C)
    (ht : t < 0) (hc : 0 < B+C) (hf : (zeros χ.G r t).Finite) :
    8 ≤ number χ.G r t := by
  obtain ⟨x,hx,_,_,P,hP,a,_,ha,_⟩ := he
  have hf' : (rootBall χ t r).Finite := hf
  have hd := hf'.sdiff (t := {x})
  have hg := PhaseCount.seven hP ht hc (hd.of_injOn ha.mapsTo ha.injOn)
  rw [ha.ncard_eq,ncard_sdiff_singleton_of_mem hx] at hg
  change 8 ≤ (rootBall χ t r).ncard
  omega

lemma single (he : AtEnd d U f χ true o (timeH H t) t r B C)
    (ht : 0 < t) (hc : 0 < B+C) : number χ.G r t = 1 := by
  obtain ⟨x,hx,_,_,P,_,a,_,ha,_⟩ := he
  have hh : rootBall χ t r = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
    intro y hy
    by_contra hne
    obtain ⟨z,hz,_⟩ := ha.surjOn (show y ∈ rootBall χ t r \ {x} from ⟨hy,hne⟩)
    have h := hz.1
    simp [Active,ht.not_gt,(mul_pos ht hc).not_gt] at h
  change (rootBall χ t r).ncard = 1
  rw [hh,ncard_singleton]

theorem four (hh : 0 < H) (hd : Geometry d) (hf : SimpleFolds d)
    (hu : ∀ t ∈ timeBox H p, smoothAt d U (timeH H t)) (hc : 0 < B+C)
    (hw : EndWindow d U f true 4 A M θ H p T C₀ B C) :
    4 ≤ (localSet d A M θ H p).encard := by
  obtain ⟨χ,o,hs⟩ := patches hw
  have ht (t : ℝ) (hm : t ∈ timeBox H p) := (hs t (abs_le.mpr hm)).1
  have hp : 0 < H^p := Real.rpow_pos_of_pos hh _
  let I := Ioo (-(H^p)) (H^p)
  have hI : I ⊆ timeBox H p := Ioo_subset_Icc_self
  have hm (t : ℝ) (h : t ∈ I) := mild_interior hd hf hu ht h
  have hsl (t : ℝ) (h : t ∈ I) := (ht t (hI h)).slice
  let u := H^p/2
  have hu' : 0 < u := half_pos hp
  have ha : -u ∈ I := by unfold I u; constructor <;> linarith
  have hb : u ∈ I := by unfold I u; constructor <;> linarith
  have hl := eight ((hs _ (abs_le.mpr (hI ha))).2
    (by rw [abs_neg,abs_of_pos hu'])) (neg_lt_zero.mpr hu') hc
    ((hsl _ ha).finite (hm _ ha))
  have hr := single ((hs _ (abs_le.mpr (hI hb))).2
    (by rw [abs_of_pos hu'])) hu' hc
  have hg := RootMotion.four isPreconnected_Ioo hsl hm ha hb (by rw [hr]; exact hl)
  have hsub : exceptional χ.G (H^T) I ⊆ exceptional χ.G (H^T) (timeBox H p) :=
    fun _ h => ⟨hI h.1,h.2⟩
  exact hg.trans ((encard_le_encard hsub).trans (lift_count hh ht))

end Corner.SingularPatch
