import Sylow.FinGroup
import Sylow.FinGroupAction
import Sylow.Partition

namespace FinGroup
theorem coset_card (G : FinGroup α)(X : Finset α) :
∀ (g : α), (G.coset.map g X).card = X.card := by
    intro g
    calc (G.coset.map g X).card = (X.map (left_mul_inj G g)).card := by rfl
         _ = X.card := by rw [X.card_map]

noncomputable def all_cosets (G : FinGroup α)(H : SubGroup G) :=
    haveI _ := G.finite
    haveI _ :  DecidableEq (Finset α) := Classical.decEq (Finset α)
    Finset.image (fun g => G.coset.map g H.S) Finset.univ

theorem all_cosets_mem (G : FinGroup α)(H : SubGroup G) :
∀ (g : α), G.coset.map g H.S ∈ G.all_cosets H := by
    intro g
    unfold all_cosets
    apply (@Finset.mem_image _ _ (Classical.decEq (Finset α))).mpr
    refine ⟨g, ?_⟩
    simp

noncomputable def index (G : FinGroup α)(H : SubGroup G) :=
    Finset.card (all_cosets G H)

theorem cosets_eq_if (G : FinGroup α) (H : SubGroup G) (g g' : α) : (G.mul (G.inv g') g) ∈ H.S → G.coset.map g H.S = G.coset.map g' H.S := by
    intro hyp
    ext x
    have h_subset (q r : α): G.mul (G.inv r) q ∈ H.S → (x ∈ G.coset.map q H.S → x ∈ G.coset.map r H.S) := by
        intro hqr hx
        unfold coset at hx
        simp at hx
        obtain ⟨ a, ha, ha2 ⟩ := hx
        unfold left_mul_inj at ha2
        dsimp at ha2
        unfold left_mul at ha2
        dsimp at ha2
        have h_calc : G.mul r (G.mul (G.inv r) (G.mul q a)) = x := by
            rw [← G.mul_assoc]
            rw [G.mul_inv]
            rw [G.one_mul]
            exact ha2
        let h := G.mul (G.inv r) (G.mul q a)
        have h_in_H : h ∈ H.S := by
            unfold h
            rw [← G.mul_assoc]
            exact H.mul_closed (G.mul (G.inv r) q) a hqr ha
        unfold coset
        simp
        use h
        refine ⟨ h_in_H, ?_ ⟩
        unfold left_mul_inj
        simp
        unfold left_mul
        simp
        rw [h_calc]
    constructor
    apply h_subset g g' hyp
    have h_inv : G.mul (G.inv g) g' ∈ H.S := by
        have h_inv_in_H : G.inv (G.mul (G.inv g') g) ∈ H.S := by
            exact H.inv_closed  (G.mul (G.inv g') g) hyp
        have h_eq_inv : G.mul (G.inv g) g' = G.inv (G.mul (G.inv g') g) := by
            rw [FinGroup.inv_prod]
            rw [FinGroup.inv_inv]
        rw [h_eq_inv]
        exact h_inv_in_H
    apply h_subset g' g h_inv

noncomputable def coset_partition {α : Type*}(G : FinGroup α)(H : SubGroup G) : Partition α G.finite :=
    let cosets := all_cosets G H
    {
        subsets := cosets,
        cover := by
            have _ : Fintype α := G.finite
            have _ : DecidableEq (Finset α) := Classical.decEq (Finset α)
            intro g
            let action := coset G
            use action.map g H.S
            constructor
            unfold cosets
            unfold all_cosets
            simp [Finset.mem_image]
            use g
            dsimp [action]
            dsimp [coset]
            unfold left_mul_inj
            rw [Finset.mem_map]
            use G.one
            constructor
            exact H.one_member
            simp
            dsimp [left_mul]
            rw [G.mul_one]
        disjoint := by
            intro a ha b hb hab
            have h_disj : ∀ A ∈ cosets, ∀ B ∈ cosets, (A ≠ B) → (∀ a' ∈ A, a' ∉ B) := by
                intro a ha b hb hab x hx
                unfold cosets at ha
                unfold all_cosets at ha
                simp at ha
                obtain ⟨ ga, hga ⟩ := ha
                unfold cosets at hb
                unfold all_cosets at hb
                simp at hb
                obtain ⟨ gb, hgb ⟩ := hb
                by_contra hxb
                have a_eq_b : a = b := by
                    rw [← hga, ← hgb]
                    apply cosets_eq_if G H ga gb
                    rw [← hga] at hx
                    dsimp [coset] at hx
                    rw [Finset.mem_map] at hx
                    obtain ⟨ h, h_in_H, h_act_a ⟩ := hx
                    dsimp [left_mul_inj] at h_act_a
                    dsimp [left_mul] at h_act_a
                    rw [← hgb] at hxb
                    dsimp [coset] at hxb
                    rw [Finset.mem_map] at hxb
                    obtain ⟨ hb, hb_in_H, hb_act_b ⟩ := hxb
                    dsimp [left_mul_inj] at hb_act_b
                    dsimp [left_mul] at hb_act_b
                    rw [← hb_act_b] at h_act_a
                    have h_calc : G.mul (G.inv gb) (G.mul ga h) =
                    G.mul (G.inv gb) (G.mul gb hb) := by rw [h_act_a]
                    conv_rhs at h_calc =>
                        rw [← G.mul_assoc]
                        rw [G.inv_mul]
                        rw [G.one_mul]
                    conv_lhs at h_calc =>
                        rw [← G.mul_assoc]
                    have h_calc2 : G.mul (G.mul (G.mul (G.inv gb) ga) h) (G.inv h) = G.mul hb (G.inv h) := by
                        rw [h_calc]
                    conv_lhs at h_calc2 =>
                        rw [G.mul_assoc]
                        rw [G.mul_inv]
                        rw [G.mul_one]
                    rw [h_calc2]
                    have h_inv_in_H : G.inv h ∈ H.S := by
                        exact H.inv_closed h h_in_H
                    exact H.mul_closed hb (G.inv h) hb_in_H h_inv_in_H
                contradiction
            constructor
            apply h_disj a ha b hb hab
            have hba : b ≠ a := by
                exact hab.symm
            apply h_disj b hb a ha hba
    }

theorem lagrange {α : Type*}(G : FinGroup α) :
∀ (H : SubGroup G),  G.order = H.order * (index G H) := by
    intro H
    have hα : DecidableEq α := Classical.decEq α
    let cosets := all_cosets G H
    let partition : Partition α G.finite := coset_partition G H
    have h : G.order = (partition.subsets.sum Finset.card) := by
        unfold FinGroup.order
        unfold FinGroup.univ
        exact partition_card α G.finite partition
    have cosets_eq : partition.subsets.sum Finset.card = partition.subsets.sum (fun _ => H.S.card) := by
        have hc : ∀ x ∈ partition.subsets, Finset.card x = H.S.card := by
            intro x hx
            dsimp [partition, coset_partition] at hx
            unfold all_cosets at hx
            simp [Finset.mem_image] at hx
            obtain ⟨ a, ha ⟩ := hx
            rw [← ha]
            apply coset_card G H.S a
        rw [Finset.sum_congr]
        rfl
        intro x hx
        exact hc x hx
    rw [cosets_eq, Finset.sum_const] at h
    rw [← SubGroup.order] at h
    simp at h
    rw [mul_comm] at h
    exact h
end FinGroup
