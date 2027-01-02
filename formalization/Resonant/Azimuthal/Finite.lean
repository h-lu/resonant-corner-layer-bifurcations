module
public import Resonant.Azimuthal.Coefficients

@[expose] public noncomputable section
namespace Corner.Azimuthal
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Meridian.Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}
open PacketLift
variable {ν : Normal} {j : Fin l}

def truncate (J : Finset ℤ) (V : Fin l → Slot → ℝ) : Packet l :=
  fun j m => if m ∈ J then series (V j) m else 0

def both (J : Finset ℤ) := J ∪ J.image Neg.neg

lemma mem_both (m : ℤ) (J : Finset ℤ) : -m ∈ both J ↔ m ∈ both J := by
  have he (n : ℤ) : n ∈ J.image Neg.neg ↔ -n ∈ J := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨k,hk,h⟩ => by rw [← h,neg_neg]; exact hk,fun hi => ⟨-n,hi,neg_neg n⟩⟩
  simp only [both,Finset.mem_union,he,neg_neg,or_comm]

lemma tends : Tendsto both atTop atTop :=
  tendsto_atTop_mono (fun _ => Finset.subset_union_left) tendsto_id

lemma real (hv : ∀ j, Waveform (𝓜 j) h (V j)) (J : Finset ℤ) :
    RealPacket 𝓜 (truncate (both J) V) := by
  intro j
  refine ⟨(both J).finite_toSet.subset ?_,fun m => ?_⟩
  · intro m hm
    by_contra hn
    exact hm (ite_eq_right (show m ∉ both J from hn))
  · by_cases hm : m ∈ both J
    · simp only [truncate,mem_both,hm,↓reduceIte]
      exact ⟨rapid (hv j) m,mirror (V j) m,dummy (hv j)⟩
    · simp only [truncate,mem_both,hm,↓reduceIte]
      exact ⟨zero_rapid,by funext z x; simp [conjugateWave],fun _ _ => trivial⟩

lemma equation (hd : ∀ j, Strip.Valid (𝓜 j) h) (hv : ∀ j, Waveform (𝓜 j) h (V j))
    (he : ∀ j, full S (𝓜 j) h b (OrthogonalTube.cast (V j)) = OrthogonalTube.cast (W j))
    (J : Finset ℤ) : Equation S 𝓜 h b (truncate J V) (truncate J W) := by
  intro j m
  unfold truncate
  split_ifs
  · have ht := full_read (hd j) (smooth_cast (hv j)) (per_cast (hv j)) S b m
    rw [he j] at ht
    exact ht.symm
  · rw [shifted,zero_main (hd j),smul_zero,sub_zero]

theorem tests (hd : ∀ j, Strip.Valid (𝓜 j) h) (hs : S.L.potential = ν.lower)
    (hv : ∀ j, Waveform (𝓜 j) h (V j)) (hw : ∀ j, Waveform (𝓜 j) h (W j))
    (he : ∀ j, full S (𝓜 j) h b (OrthogonalTube.cast (V j)) = OrthogonalTube.cast (W j))
    (J : Finset ℤ) :
    RealPacket 𝓜 (truncate (both J) V) ∧ RealPacket 𝓜 (truncate (both J) W) ∧
    PacketGap.Residual ν 𝓜 h b (truncate (both J) V) (truncate (both J) W) :=
  ⟨real hv J,real hw J,CylinderOp.reverse hd hs (real hv J) (equation hd hv he _)⟩

end Corner.Azimuthal
