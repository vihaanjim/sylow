import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic

import Sylow.FinGroup
import Sylow.FinGroupAction
import Sylow.Lagrange
import Sylow.Orbits

structure SylowSize (G : FinGroup α) where
    p : Nat
    k : Nat
    m : Nat
    hpp : prime p
    hsize : G.order = p^k * m
    hmax : ¬ (p | m)
    hnz : 0 < p^k

namespace SylowSize
def n {G : FinGroup α} (Q : SylowSize G) : Nat := Q.p ^ Q.k
lemma divides {G : FinGroup α} (Q : SylowSize G) : Q.n | G.order := by
    unfold Divides
    unfold n
    use Q.m
    rewrite [Q.hsize]
    rw [Nat.mul_comm]
end SylowSize

namespace FinGroup
/-
theorem sylow_1(G : FinGroup α)(Q : SylowSize G) :
∃ (H : SubGroup G), H.S.card = Q.n := by
    sorry
-/

theorem sylow_2(G : FinGroup α)(H K : SubGroup G)(Q : SylowSize G) :
H.order = K.order → H.order = Q.n → ∃ (g : α), ∀ (h : α), h ∈ H.S → G.conj.map g h ∈ K.S := by
    intro hHK hHQ
    let Ω := G.all_cosets K
    have hΩm : Ω.card = Q.m := by
        apply Nat.mul_left_cancel (n := Q.n)
        · unfold SylowSize.n; exact Q.hnz
        · calc
              Q.n * Ω.card = K.order * Ω.card := by rw [<- hHK, hHQ]
              _ = K.order * (index G K) := by simp [Ω, index]
              _ = G.order := by rw [lagrange]
              _ = Q.p ^ Q.k * Q.m := by rw [Q.hsize]
              _ = Q.n * Q.m := by unfold SylowSize.n; rfl
    have hΩ : ¬ (Q.p | Ω.card) := by rw [hΩm]; exact Q.hmax
    let α' := {x : α // x ∈ H.S}
    -- lift H to a group in the natural way
    let HG : FinGroup α' := {
        finite := by apply Fintype.subtype (s := H.S); simp
        mul := fun h1 h2 => ⟨G.mul h1 h2, by apply H.mul_closed; simp; simp⟩
        one := ⟨G.one, H.one_member⟩
        inv := fun h => ⟨G.inv h, by apply H.inv_closed; simp⟩
        mul_assoc := by simp [G.mul_assoc]
        mul_one := by simp [G.mul_one]
        one_mul := by simp [G.one_mul]
        mul_inv := by simp [G.mul_inv]
        inv_mul := by simp [G.inv_mul]
    }
    have one_compat : ↑HG.one = G.one := by dsimp
    have mul_compat : ∀ (h1 h2 : α'), ↑(HG.mul h1 h2) = G.mul ↑h1 ↑h2 := by intro h1 h2; dsimp [mul]
    have inv_compat : ∀ (h : α'), ↑(HG.inv h) = G.inv ↑h := by intro h; dsimp [inv]
    have hHGOrd : HG.order = Q.n := by
        dsimp [order, univ, Finset.univ]
        calc
            (Fintype.elems (α := α')).card = Fintype.card α' := rfl
            _ = H.S.card := by simp [α']
            _ = Q.n := hHQ
    -- define left multiplication by HG on Ω
    let ω := {x : Finset α // x ∈ Ω}
    have hω : Fintype ω := by apply Fintype.subtype (s := Ω); simp
    let A : FinGroupAction HG ω := {
        finite := hω
        map := fun h gK => ⟨G.coset.map ↑h ↑gK, by
                                                dsimp [Ω]
                                                unfold FinGroup.all_cosets
                                                simp
                                                have hgK : ↑gK ∈ Ω := gK.2
                                                dsimp [Ω] at hgK
                                                unfold FinGroup.all_cosets at hgK
                                                simp [Finset.mem_image] at hgK
                                                obtain ⟨ g, hg ⟩ := hgK
                                                rw [← hg]
                                                use G.mul ↑h g
                                                rw [G.coset.is_assoc]
                                                  ⟩
        one_act := by
            intro x
            apply Subtype.ext
            simp
            rw [G.coset.one_act]
        is_assoc := by
            intro a b x
            apply Subtype.ext
            simp
            rw [G.coset.is_assoc]
    }
    let P := orbit_partition HG A (hβ := hω)
    have hSing : ∃ (x : ω), ({x} : Finset ω) ∈ P.subsets := by
            have orb_div_pk : ∀ p ∈ P.subsets, p.card | Q.n := by
                intro p hp
                unfold P at hp
                unfold orbit_partition at hp
                simp at hp
                unfold all_orbits at hp
                simp only [Finset.mem_image] at hp
                obtain ⟨ a, ha1, ha2 ⟩ := hp
                rw [← ha2]
                use (HG.stab A a).order
                rw [mul_comm]
                rw [<- hHGOrd]
                exact orbit_stab HG A a
            have omega_card : P.subsets.sum Finset.card = Ω.card := by
                rewrite [<- partition_card ω hω P]
                calc
                    _ = Fintype.card ω := rfl
                    _ = Ω.card := by simp [ω]
            have orb_one_or_div_p : ∀ p ∈ P.subsets, p.card = 1 ∨ (Q.p | p.card) := by
                intro p hp
                have h_div := orb_div_pk p hp
                simp [SylowSize.n] at h_div
                rw [or_iff_not_imp_left]
                intro h_neq_one
                have hp_prime : Nat.Prime Q.p := by
                    rw [Nat.prime_def_lt]
                    constructor
                    exact Q.hpp.1
                    intro m hm1 hm2
                    have hm_div : m | Q.p := by
                        unfold Divides
                        obtain ⟨ k, hk ⟩ := hm2
                        use k
                        rw [mul_comm]
                        exact hk
                    have m_neq_p : m ≠ Q.p := by omega
                    exact (Q.hpp.2 m hm_div).resolve_right m_neq_p
                have h_div' : p.card ∣ Q.p ^ Q.k := by
                    obtain ⟨ k, hk ⟩ := h_div
                    use k
                    rw [mul_comm]
                    exact hk
                have h_p_pow : ∃ i ≤ Q.k, p.card = Q.p ^ i := by
                    exact (Nat.dvd_prime_pow hp_prime).mp h_div'
                obtain ⟨ i, hi1, hi2 ⟩ := h_p_pow
                have i_neq_0 : i ≠ 0 := by
                    by_contra i_eq_zero
                    rw [i_eq_zero] at hi2
                    rw [Nat.pow_zero] at hi2
                    contradiction
                unfold Divides
                use Q.p ^ (i - 1)
                rw [hi2]
                rw [mul_comm]
                rw [← Nat.pow_succ']
                have h : (i - 1).succ = i := by omega
                rw [h]
            by_contra hc
            have orb_div_p : ∀ p ∈ P.subsets, Q.p | p.card := by
                intro p hp
                apply Or.elim (orb_one_or_div_p p hp) ?_ ?_
                · intro h
                  apply Finset.card_eq_one.mp at h
                  obtain ⟨a, h⟩ := h
                  have hcontra : ∃ x, {x} ∈ P.subsets := by
                      refine ⟨a, ?_⟩
                      rewrite [<- h]
                      exact hp
                  contradiction
                · intro h; exact h
            have p_div_omega : Q.p | Ω.card := by
                rewrite [<- omega_card]
                -- ⊢ Q.p | P.subsets.sum Finset.card
                apply (Finset.sum_induction Finset.card (fun n => Q.p | n) ?_ ?_ ?_)
                · -- ⊢ ∀ (a b : ℕ), (Q.p | a) → (Q.p | b) → (Q.p | a + b)
                  unfold Divides
                  intro a b ha hb
                  obtain ⟨k1, ha⟩ := ha
                  obtain ⟨k2, hb⟩ := hb
                  refine ⟨k1 + k2, ?_⟩
                  rewrite [ha, hb]
                  rw [Nat.right_distrib]
                · -- ⊢ Q.p | 0
                  unfold Divides
                  refine ⟨0, ?_⟩
                  rw [Nat.zero_mul]
                · exact orb_div_p
            contradiction
    obtain ⟨⟨co, hCo⟩, hSing'⟩ := hSing
    simp [Ω, all_cosets] at hCo
    obtain ⟨g, hCo'⟩ := hCo
    refine ⟨G.inv g, ?_⟩
    intro h hMem
    simp [conj]
    have hgh : G.mul h g ∈ co := by
        have hH : ∀ (h : H.S), A.map h ⟨ co, hCo ⟩  = co := by
            intro h
            unfold P at hSing'
            unfold orbit_partition at hSing'
            simp at hSing'
            unfold all_orbits at hSing'
            simp only [Finset.mem_image] at hSing'
            obtain ⟨ a, ha ⟩ := hSing'
            unfold FinGroup.orbit at ha
            simp at ha
            let : DecidableEq ω := Classical.decEq ω
            have ha_mem : a ∈ Finset.image (fun g => A.map g a) Finset.univ := by
                simp only [Finset.mem_image]
                use ⟨ G.one, H.one_member ⟩
                constructor
                simp only [Finset.mem_univ]
                rw [A.one_act]
            have ha_mem' : a ∈ ({⟨co, hCo⟩} : Finset ω) := by
                rw [← ha]
                exact ha_mem
            have ha_eq : a = (⟨co, hCo⟩ : ω) := by
                exact Finset.mem_singleton.mp ha_mem'
            rw [← ha_eq]
            have h_ha_mem : ↑(A.map h a) ∈ Finset.image (fun g => A.map g a) Finset.univ := by
                simp only [Finset.mem_image]
                use h
                constructor
                exact Finset.mem_univ h
                rfl

            have h_ha_mem' : A.map h a ∈ ({⟨co, hCo⟩} : Finset ω) := by
                rw [← ha]
                exact h_ha_mem
            have ha_eq : A.map h a = (⟨co, hCo⟩ : ω) := by
                exact Finset.mem_singleton.mp h_ha_mem'
            have ha_val := congrArg Subtype.val ha_eq
            exact ha_val
        have hh := hH ⟨ h, hMem ⟩
        dsimp [A] at hh
        rw [← hCo'] at hh
        rw [← G.coset.is_assoc] at hh
        have h_subset :  G.coset.map (G.mul h g) K.S ⊆ G.coset.map g K.S := Finset.subset_of_eq hh
        rw [← hCo']
        apply h_subset
        unfold FinGroup.coset
        simp
        use G.one
        constructor
        exact K.one_member
        unfold FinGroup.left_mul_inj
        simp
        unfold FinGroup.left_mul
        simp
        rw [G.mul_one]


    rewrite [<- hCo'] at hgh
    simp [coset, left_mul_inj, left_mul] at hgh
    obtain ⟨g', ⟨hg'k, hg'h⟩⟩ := hgh
    -- ⊢ G.mul (G.mul (G.inv g) h) (G.inv (G.inv g)) ∈ K.S
    have hFinal : G.mul (G.mul (G.inv g) h) (G.inv (G.inv g)) = g' := by calc
        G.mul (G.mul (G.inv g) h) (G.inv (G.inv g)) = G.mul (G.mul (G.inv g) h) g := by rw [inv_inv]
        _ = G.mul (G.inv g) (G.mul h g) := by rw [mul_assoc]
        _ = G.mul (G.inv g) (G.mul g g') := by rw [<- hg'h]
        _ = G.mul (G.mul (G.inv g) g) g' := by rw [<- mul_assoc]
        _ = G.mul G.one g' := by rw [inv_mul]
        _ = g' := by rw [one_mul]
    rewrite [hFinal]
    exact hg'k

/-
theorem sylow_3(G : FinGroup α)(Q : SylowSize G)(S : Finset (Finset α)) :
(∀ (H : SubGroup G), H.S ∈ S ↔ H.order = Q.n) → (S.card | Q.m) ∧ ∃ (a : Nat), S.card = Q.p*a + 1 := by
    sorry
-/
end FinGroup
